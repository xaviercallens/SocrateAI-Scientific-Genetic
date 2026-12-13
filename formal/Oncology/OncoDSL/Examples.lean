/-
  OncoDSL/Examples.lean: the same toy graph as `oncograph.py selftest`, as DSL text, with proofs by kernel evaluation.
  Drafted 2026-12-09 by a language model; not human-reviewed.
-/
import OncoDSL.Core
open OncoDSL

oncograph Toy where
  subclass "cancer" of "disease"
  subclass "breast" of "cancer"
  subclass "lung" of "cancer"
  subclass "tnbc" of "breast"
  overlap "P1" "P2" : partial_
  overlap "P2" "P3" : noneKnown
  overlap "P1" "P3" : noneKnown
  cohort "c1" from "P1"
  cohort "c1b" from "P1"
  cohort "c2" from "P2"
  cohort "c3" from "P3"
  claim "a" : positive reads "c1" as discovery concerns "breast"
  claim "b" : positive reads "c2" as replication concerns "breast"
  claim "c" : positive reads "c3" as replication concerns "breast"
  claim "e" : positive reads "c1" as train, "c1b" as test concerns "lung"
  claim "f" : null reads "c3" as evaluation concerns "tnbc"
  claim "g" : null reads "c3" as evaluation concerns "tnbc"
  link "b" replicates "a"
  link "c" replicates "a"

/-- R1 catches b replicating a: P1 and P2 overlap partly. -/
theorem toy_r1_catches : Toy.r1Errors = [("b", "a")] := by decide +kernel
theorem toy_r1_not_ok : Toy.r1Ok = false := by decide +kernel
/-- R2: e trains and tests inside P1. -/
theorem toy_r2 : Toy.sharedTrainTest "e" = ["P1"] := by decide +kernel
/-- R3: two null claims on one evaluation sample are one unit. -/
theorem toy_r3 : Toy.evidenceUnits "tnbc" .null = 1 := by decide +kernel
/-- Generalising to cancer works (breast and lung both supported); TNBC alone does not generalise. -/
theorem toy_gen_cancer : Toy.generalises "cancer" = true := by decide +kernel
theorem toy_gen_breast : Toy.generalises "breast" = false := by decide +kernel

#print axioms OncoDSL.G.r1Ok_sound
#print axioms OncoDSL.G.generalises_sound
#print axioms toy_r1_catches
