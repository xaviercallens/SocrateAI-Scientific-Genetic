/-
  OncoDSL/Core.lean: a small domain language for oncology evidence graphs, and proofs that its checks mean what they say.
  Drafted 2026-12-09 by a language model; no human has read these proofs. Core Lean only (no Mathlib).

  A graph holds IS_A edges, population overlaps, cohorts, claims and links between claims. The DSL command `oncograph`
  builds one. Checks (same rules as ontology/oncograph.py, R1-R3):
    R1  a replication needs populations that are not identical or partly overlapping with the original's;
    R2  train and test drawn from one population are an internal hold-out;
    R3  claims of one direction on one concept with the same evaluation populations are one evidence unit.
  PROVED HERE: if `r1Ok` holds, no replication link joins identical or partly overlapping populations; a generalisation
  is reported only with two distinct supporting child concepts. NOT PROVED HERE: that the data are true, that
  "noneKnown" means independence, or anything about a patient or a treatment.
-/
namespace OncoDSL

inductive Overlap | noneKnown | unknown | partial_ | identical deriving DecidableEq, Repr
inductive Dir | positive | null | notTestable | superseded | registeredNotRun | fail | closed deriving DecidableEq, Repr
inductive Role | discovery | train | test | evaluation | replication deriving DecidableEq, Repr
inductive Rel | replicates | attemptsReplication | reproduces | supersedes | summarises | follows deriving DecidableEq, Repr

structure Cohort where
  id : String
  pop : String
deriving DecidableEq, Repr

structure Claim where
  id : String
  dir : Dir
  uses : List (String × Role)
  about : List String
deriving DecidableEq, Repr

structure G where
  isa : List (String × String) := []
  overlaps : List (String × String × Overlap) := []
  cohorts : List Cohort := []
  claims : List Claim := []
  links : List (String × Rel × String) := []
deriving Repr

namespace G

def popOfCohort (g : G) (c : String) : List String :=
  (g.cohorts.filter (fun x => x.id == c)).map (·.pop)

def claim? (g : G) (id : String) : Option Claim := g.claims.find? (fun c => c.id == id)

/-- Populations used by a claim. A cohort with no recorded population contributes "?cohort". -/
def popsOf (g : G) (id : String) : List String :=
  match g.claim? id with
  | none => []
  | some c => c.uses.flatMap (fun u => match g.popOfCohort u.1 with | [] => ["?" ++ u.1] | ps => ps)

def overlapOf (g : G) (a b : String) : Overlap :=
  if a == b then .identical
  else match g.overlaps.find? (fun o => (o.1 == a && o.2.1 == b) || (o.1 == b && o.2.1 == a)) with
    | some o => o.2.2
    | none => .unknown

def isReplication : Rel → Bool
  | .replicates | .attemptsReplication => true
  | _ => false

def badOverlap : Overlap → Bool
  | .identical | .partial_ => true
  | _ => false

/-- True when some pair of populations of the two claims is identical or partly overlapping. -/
def badPair (g : G) (r o : String) : Bool :=
  (g.popsOf r).any fun p1 => (g.popsOf o).any fun p2 => badOverlap (g.overlapOf p1 p2)

/-- Replication links that break R1 (errors). -/
def r1Errors (g : G) : List (String × String) :=
  (g.links.filter fun l => isReplication l.2.1 && g.badPair l.1 l.2.2).map fun l => (l.1, l.2.2)

def r1Ok (g : G) : Bool := (g.r1Errors).isEmpty

/-- Replication links with an unknown overlap (warnings; independence not certified). -/
def r1Warnings (g : G) : List (String × String) :=
  (g.links.filter fun l => isReplication l.2.1 &&
      (g.popsOf l.1).any fun p1 => (g.popsOf l.2.2).any fun p2 => g.overlapOf p1 p2 == .unknown).map fun l => (l.1, l.2.2)

/-- R2: populations shared by the train and the test cohorts of one claim. -/
def sharedTrainTest (g : G) (id : String) : List String :=
  match g.claim? id with
  | none => []
  | some c =>
    let pops (r : Role) := (c.uses.filter (fun u => u.2 == r)).flatMap (fun u => g.popOfCohort u.1)
    (pops .train).filter (fun p => (pops .test).contains p)

/-- R3: evaluation populations of a claim (sorted not needed: compared as lists after dedup by the caller). -/
def evalPops (g : G) (id : String) : List String :=
  match g.claim? id with
  | none => []
  | some c => ((c.uses.filter (fun u => u.2 == .evaluation)).flatMap (fun u => g.popOfCohort u.1)).eraseDups

/-- Number of distinct evaluation-population sets among claims about `k` with direction `d`: the evidence units. -/
def evidenceUnits (g : G) (k : String) (d : Dir) : Nat :=
  ((g.claims.filter fun c => c.dir == d && c.about.contains k && !(g.evalPops c.id).isEmpty).map
    fun c => (g.evalPops c.id).mergeSort (fun a b => a ≤ b)).eraseDups.length

def children (g : G) (c : String) : List String := (g.isa.filter fun e => e.2 == c).map (·.1)

/-- Concepts at or below `c`, with a fuel bound (the IS_A graph is acyclic, so |isa|+1 steps suffice). -/
def belowN (g : G) : Nat → String → List String
  | 0, c => [c]
  | n + 1, c => c :: ((g.children c).flatMap fun x => belowN g n x)

def below (g : G) (c : String) : List String := g.belowN (g.isa.length + 1) c

def supports (g : G) (k : String) : Bool :=
  g.claims.any fun c => c.dir == .positive && c.about.contains k

/-- Children of `c` that have a supporting claim at or below them. -/
def supportingChildren (g : G) (c : String) : List String :=
  (g.children c).filter fun x => (g.below x).any g.supports

/-- Generalisation to `c` is reported only when two different children both have supporting evidence.
    (A child listed twice does not count twice: the test is a ≠ b.) -/
def generalises (g : G) (c : String) : Bool :=
  (g.supportingChildren c).any fun a => (g.supportingChildren c).any fun b => a != b

/-! ### What the checks mean -/

theorem r1Ok_sound (g : G) (h : g.r1Ok = true) :
    ∀ l ∈ g.links, isReplication l.2.1 = true → g.badPair l.1 l.2.2 = false := by
  intro l hl hr
  cases hb : g.badPair l.1 l.2.2 with
  | false => rfl
  | true =>
    have hmem : (l.1, l.2.2) ∈ g.r1Errors := by
      unfold r1Errors
      exact List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨hl, by simp [hr, hb]⟩, rfl⟩
    unfold r1Ok at h
    have he := List.isEmpty_iff.mp h
    rw [he] at hmem
    simp at hmem

theorem generalises_sound (g : G) (c : String) (h : g.generalises c = true) :
    ∃ a b, a ∈ g.supportingChildren c ∧ b ∈ g.supportingChildren c ∧ a ≠ b := by
  unfold generalises at h
  obtain ⟨a, ha, h2⟩ := List.any_eq_true.mp h
  obtain ⟨b, hb, h3⟩ := List.any_eq_true.mp h2
  exact ⟨a, b, ha, hb, by intro e; subst e; simp at h3⟩

end G

/-! ### The DSL -/

declare_syntax_cat onco_use
syntax str " as " ident : onco_use

declare_syntax_cat onco_item
syntax "overlap " str str " : " ident : onco_item
syntax "cohort " str " from " str : onco_item
syntax "subclass " str " of " str : onco_item
syntax "claim " str " : " ident " reads " onco_use,* " concerns " str,* : onco_item
syntax "link " str ident str : onco_item

/-- `oncograph name where item*` defines `name : OncoDSL.G`. -/
syntax "oncograph " ident " where " (ppLine onco_item)* : command

open Lean in
macro_rules
  | `(oncograph $n where $items*) => do
    let fs ← items.mapM fun it => do
      match it with
      | `(onco_item| overlap $a:str $b:str : $o:ident) =>
        `(fun (g : G) => { g with overlaps := g.overlaps ++ [($a, $b, $(mkIdent (`OncoDSL.Overlap ++ o.getId)))] })
      | `(onco_item| cohort $c:str from $p:str) =>
        `(fun (g : G) => { g with cohorts := g.cohorts ++ [{ id := $c, pop := $p }] })
      | `(onco_item| subclass $a:str of $b:str) =>
        `(fun (g : G) => { g with isa := g.isa ++ [($a, $b)] })
      | `(onco_item| claim $i:str : $d:ident reads $us,* concerns $ks,*) => do
        let uses ← us.getElems.mapM fun u => match u with
          | `(onco_use| $c:str as $r:ident) => `(($c, $(mkIdent (`OncoDSL.Role ++ r.getId))))
          | _ => Macro.throwUnsupported
        `(fun (g : G) => { g with claims := g.claims ++ [{ id := $i, dir := $(mkIdent (`OncoDSL.Dir ++ d.getId)), uses := [$uses,*], about := [$ks,*] }] })
      | `(onco_item| link $a:str $r:ident $b:str) =>
        `(fun (g : G) => { g with links := g.links ++ [($a, $(mkIdent (`OncoDSL.Rel ++ r.getId)), $b)] })
      | _ => Macro.throwUnsupported
    `(def $n : G := [$fs,*].foldl (fun g f => f g) ({} : G))

end OncoDSL
