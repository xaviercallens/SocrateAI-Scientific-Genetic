/-
  TopoStability_v3.lean — pinned imports, 2026-11-17
  (protocol/PREREG-G0.2c-lean-imports.md). Produced by a language model; no
  human has read these proofs. Identical to TopoStability_v2.lean except
  that the blanket Mathlib import is replaced by the modules listed below.
-/
/-
  TopoStability_v2.lean — repair of TopoStability.lean, 2026-11-17
  (protocol/PREREG-G0.2b-lean-repair.md). Produced by a language model; no
  human has read these proofs. Statements, definitions and imports are
  those of the original file; only four proof bodies differ:
    ripsSimplex_empty   Finset.not_mem_empty -> Finset.notMem_empty
    ripsValue_le_iff    membership in the product stated explicitly
    sqrt_not_lipschitz  field_simp closes the goal alone; div_lt_div_iff
                        replaced by one_div_lt_one_div_of_lt
    sqrt_holder_half    rwa replaced by rw then linarith
  The audit sentence in the original header below is a claim, not a result:
  see results/lean_gate_log.txt and results/lean_gate_v2_log.txt.
-/
/-
================================================================================
  TopoStability.lean

  Stabilité de la filtration de Vietoris–Rips construite sur une matrice de
  dissimilarité transcriptomique.

  Auteurs : X. Callens, A. Callens, H. Maurin
  Composant formel du programme HoloAlg — couche « TDA / oncogénomique ».

--------------------------------------------------------------------------------
  PÉRIMÈTRE — À LIRE AVANT TOUTE CITATION
--------------------------------------------------------------------------------
  CE FICHIER PROUVE (Tier A, machine-vérifiable) :
    (1) La famille (Rips d t)_{t ∈ ℝ} est une filtration : chaque niveau est un
        complexe simplicial abstrait (clos par sous-ensembles) et la famille est
        croissante en t.
    (2) Si deux matrices de dissimilarité sont ε-proches en norme sup, alors les
        filtrations de Rips associées sont ε-entrelacées au niveau simplicial.
    (3) La valeur de filtration (diamètre d'un simplexe) est 1-lipschitzienne
        vis-à-vis de la perturbation sup de la matrice de dissimilarité.
    (4) La transformation corrélation → distance  d = 1 − ρ  est une isométrie
        pour la norme sup, donc transporte (3) sans dégradation de constante.
    (5) Réfutation arithmétique explicite de l'hypothèse « verrou Sym² ⟹
        acyclicité » avancée dans un brouillon antérieur (Annexe, §6).

  CE FICHIER NE PROUVE PAS :
    (a) Le théorème de stabilité algébrique / d'isométrie
        (Cohen-Steiner–Edelsbrunner–Harer 2007 ; Chazal et al. 2009 ;
         Bauer–Lesnick 2015). Il n'est pas formalisé dans Mathlib à ce jour.
        Les résultats (2)–(3) ci-dessus établissent exactement l'HYPOTHÈSE de ce
        théorème ; la conclusion  d_B(Dgm_k(d), Dgm_k(e)) ≤ ε  est importée de la
        littérature (Tier B), non dérivée ici.
    (b) Le moindre énoncé biologique, pharmacologique ou clinique.
        Aucun théorème de ce fichier ne porte sur une cellule, une tumeur, un
        médicament ou un patient.

  AUDIT : aucune déclaration `axiom`, aucun `sorry`, aucun `admit`.
  Les commandes `#print axioms` en fin de fichier doivent renvoyer uniquement
  [propext, Classical.choice, Quot.sound] — les trois axiomes standards de
  Mathlib, et rien d'autre.
================================================================================
-/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
set_option autoImplicit false

namespace HoloAlg.TDA

variable {V : Type*} [DecidableEq V]

/-! ############################################################################
    §1. MATRICES DE DISSIMILARITÉ ET PROXIMITÉ EN NORME SUP
    ############################################################################ -/

/-- Une matrice de dissimilarité sur l'ensemble d'indices `V` (gènes, ou
échantillons). Aucune hypothèse d'axiome métrique n'est requise pour les
résultats de ce fichier : seule la valeur numérique compte. -/
abbrev Dissim (V : Type*) : Type _ := V → V → ℝ

/-- `Close ε d e` : les deux matrices sont ε-proches en norme sup.
Énoncé point par point plutôt que via un `iSup`, ce qui évite toute question
d'existence de borne supérieure et rend l'énoncé valable pour `V` infini. -/
def Close (ε : ℝ) (d e : Dissim V) : Prop :=
  ∀ a b : V, |d a b - e a b| ≤ ε

theorem Close.symm {ε : ℝ} {d e : Dissim V} (h : Close ε d e) : Close ε e d := by
  intro a b
  rw [abs_sub_comm]
  exact h a b

theorem Close.mono {ε ε' : ℝ} {d e : Dissim V} (hle : ε ≤ ε') (h : Close ε d e) :
    Close ε' d e :=
  fun a b => le_trans (h a b) hle

theorem Close.trans {ε δ : ℝ} {d e f : Dissim V}
    (h₁ : Close ε d e) (h₂ : Close δ e f) : Close (ε + δ) d f := by
  intro a b
  have hstep : |d a b - f a b| ≤ |d a b - e a b| + |e a b - f a b| :=
    abs_sub_le (d a b) (e a b) (f a b)
  have := h₁ a b
  have := h₂ a b
  linarith

theorem Close.refl (d : Dissim V) : Close 0 d d := by
  intro a b
  simp

/-! ############################################################################
    §2. LE COMPLEXE DE VIETORIS–RIPS COMME FILTRATION
    ############################################################################ -/

/-- Un ensemble fini `σ` de sommets est un simplexe du complexe de Rips à
l'échelle `t` lorsque son diamètre pour `d` n'excède pas `t`. -/
def RipsSimplex (d : Dissim V) (t : ℝ) (σ : Finset V) : Prop :=
  ∀ a ∈ σ, ∀ b ∈ σ, d a b ≤ t

/-- **Propriété de complexe simplicial.** Toute face d'un simplexe de Rips est un
simplexe de Rips. C'est ce qui autorise à parler d'homologie simpliciale à
chaque niveau. -/
theorem ripsSimplex_of_subset (d : Dissim V) (t : ℝ) {σ τ : Finset V}
    (hsub : τ ⊆ σ) (h : RipsSimplex d t σ) : RipsSimplex d t τ :=
  fun a ha b hb => h a (hsub ha) b (hsub hb)

/-- **Propriété de filtration.** La famille est croissante en l'échelle `t`,
ce qui induit les morphismes de transition du module de persistance. -/
theorem ripsSimplex_mono (d : Dissim V) {t t' : ℝ} (hle : t ≤ t') {σ : Finset V}
    (h : RipsSimplex d t σ) : RipsSimplex d t' σ :=
  fun a ha b hb => le_trans (h a ha b hb) hle

/-- L'ensemble vide et les singletons sont des simplexes à toute échelle :
la filtration n'est jamais vide (non-vacuité de la construction). -/
theorem ripsSimplex_empty (d : Dissim V) (t : ℝ) : RipsSimplex d t (∅ : Finset V) := by
  intro a ha
  exact absurd ha (Finset.notMem_empty a)

/-! ############################################################################
    §3. ENTRELACEMENT — RÉSULTAT CENTRAL
    ############################################################################ -/

/-- **Théorème d'entrelacement simplicial.**
Si `d` et `e` sont ε-proches en norme sup, tout simplexe de Rips de `d` à
l'échelle `t` est un simplexe de Rips de `e` à l'échelle `t + ε`.

C'est l'inclusion  Rips(d, t) ⊆ Rips(e, t + ε)  qui constitue une moitié du carré
d'entrelacement. -/
theorem rips_shift {ε : ℝ} {d e : Dissim V} (hde : Close ε d e) (t : ℝ)
    {σ : Finset V} (h : RipsSimplex d t σ) : RipsSimplex e (t + ε) σ := by
  intro a ha b hb
  have habs := abs_le.mp (hde a b)
  have hd := h a ha b hb
  linarith [habs.1, habs.2]

/-- Les deux inclusions du carré d'entrelacement, énoncées ensemble. -/
theorem rips_interleaving {ε : ℝ} {d e : Dissim V} (hde : Close ε d e) (t : ℝ)
    (σ : Finset V) :
    (RipsSimplex d t σ → RipsSimplex e (t + ε) σ) ∧
    (RipsSimplex e t σ → RipsSimplex d (t + ε) σ) :=
  ⟨rips_shift hde t, rips_shift hde.symm t⟩

/-- **Commutation du carré d'entrelacement.**
Aller-retour  Rips(d,t) → Rips(e,t+ε) → Rips(d,t+2ε).  Le composé coïncide avec
le morphisme de transition de la filtration de `d`, ce qui est précisément la
condition de ε-entrelacement au sens de Chazal et al. -/
theorem rips_interleaving_roundtrip {ε : ℝ} {d e : Dissim V} (hde : Close ε d e)
    (t : ℝ) {σ : Finset V} (h : RipsSimplex d t σ) :
    RipsSimplex d (t + ε + ε) σ :=
  rips_shift hde.symm (t + ε) (rips_shift hde t h)

/-! ############################################################################
    §4. VALEUR DE FILTRATION ET CARACTÈRE 1-LIPSCHITZIEN
    ############################################################################ -/

/-- Non-vacuité auxiliaire : le produit cartésien d'un `Finset` non vide avec
lui-même est non vide. Prouvé à la main pour ne dépendre d'aucune API annexe. -/
theorem prod_nonempty {σ : Finset V} (hσ : σ.Nonempty) : (σ ×ˢ σ).Nonempty := by
  obtain ⟨a, ha⟩ := hσ
  exact ⟨(a, a), Finset.mem_product.mpr ⟨ha, ha⟩⟩

/-- **Valeur de filtration** d'un simplexe non vide : le diamètre de `σ` pour la
matrice `d`. C'est l'instant d'apparition de `σ` dans la filtration. -/
noncomputable def ripsValue (d : Dissim V) (σ : Finset V) (hσ : σ.Nonempty) : ℝ :=
  (σ ×ˢ σ).sup' (prod_nonempty hσ) (fun p => d p.1 p.2)

/-- La valeur de filtration caractérise l'appartenance au complexe :
`σ` apparaît à l'échelle `t` si et seulement si son diamètre est au plus `t`. -/
theorem ripsValue_le_iff (d : Dissim V) {σ : Finset V} (hσ : σ.Nonempty) (t : ℝ) :
    ripsValue d σ hσ ≤ t ↔ RipsSimplex d t σ := by
  constructor
  · intro hle a ha b hb
    refine le_trans ?_ hle
    have hab : (a, b) ∈ σ ×ˢ σ := Finset.mem_product.mpr ⟨ha, hb⟩
    exact Finset.le_sup' (fun p : V × V => d p.1 p.2) hab
  · intro hσt
    apply Finset.sup'_le
    rintro ⟨a, b⟩ hab
    rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
    exact hσt a ha b hb

/-- Le diamètre est atteint : `σ` appartient bien à son propre niveau. -/
theorem ripsSimplex_ripsValue (d : Dissim V) {σ : Finset V} (hσ : σ.Nonempty) :
    RipsSimplex d (ripsValue d σ hσ) σ :=
  (ripsValue_le_iff d hσ _).mp le_rfl

/-- **THÉORÈME PRINCIPAL — 1-lipschitzianité de la fonction de filtration.**

Si les matrices de dissimilarité `d` et `e` diffèrent d'au plus `ε` en norme sup,
alors les instants d'apparition de tout simplexe diffèrent d'au plus `ε` :

    ‖ diam_d(σ) − diam_e(σ) ‖ ≤ ‖ d − e ‖_∞

C'est l'hypothèse exacte du théorème de stabilité algébrique. Conjuguée à ce
dernier (résultat externe, non formalisé ici), elle donne
`d_B(Dgm_k(Rips d), Dgm_k(Rips e)) ≤ ε` pour tout degré homologique `k`. -/
theorem ripsValue_lipschitz {ε : ℝ} {d e : Dissim V} (hde : Close ε d e)
    {σ : Finset V} (hσ : σ.Nonempty) :
    |ripsValue d σ hσ - ripsValue e σ hσ| ≤ ε := by
  rw [abs_sub_le_iff]
  constructor
  · have h1 : RipsSimplex e (ripsValue e σ hσ) σ := ripsSimplex_ripsValue e hσ
    have h2 : RipsSimplex d (ripsValue e σ hσ + ε) σ := rips_shift hde.symm _ h1
    have h3 : ripsValue d σ hσ ≤ ripsValue e σ hσ + ε :=
      (ripsValue_le_iff d hσ _).mpr h2
    linarith
  · have h1 : RipsSimplex d (ripsValue d σ hσ) σ := ripsSimplex_ripsValue d hσ
    have h2 : RipsSimplex e (ripsValue d σ hσ + ε) σ := rips_shift hde _ h1
    have h3 : ripsValue e σ hσ ≤ ripsValue d σ hσ + ε :=
      (ripsValue_le_iff e hσ _).mpr h2
    linarith

/-! ############################################################################
    §5. TRANSFORMATION CORRÉLATION → DISTANCE
    ############################################################################

    En transcriptomique, la matrice d'entrée est une matrice de corrélation ρ
    (Pearson ou Spearman) convertie en dissimilarité. Le choix de la conversion
    n'est pas neutre pour la stabilité :

      • d = 1 − ρ           : isométrie pour la norme sup (constante 1). Prouvé.
      • d = 1 − |ρ|         : 1-lipschitzien (|·| est 1-lipschitzien). Prouvé.
      • d = sqrt(2(1 − ρ))  : AUCUNE constante de Lipschitz n'existe (prouvé en
                              §5bis), et le module de continuité exact est en
                              sqrt(ε) (prouvé en §5bis). C'est ce qui motive le
                              choix de 1 − ρ dans le protocole.
    ############################################################################ -/

/-- Conversion corrélation → dissimilarité retenue dans le protocole. -/
def corrToDist (r : ℝ) : ℝ := 1 - r

/-- La conversion est une isométrie de ℝ : elle ne dégrade pas la constante. -/
theorem corrToDist_isometry (r s : ℝ) : |corrToDist r - corrToDist s| = |r - s| := by
  unfold corrToDist
  rw [show (1 - r) - (1 - s) = -(r - s) by ring, abs_neg]

/-- Transport de la proximité des matrices de corrélation vers les matrices de
dissimilarité, à constante inchangée. -/
theorem corrToDist_close {δ : ℝ} {R S : Dissim V}
    (h : ∀ a b : V, |R a b - S a b| ≤ δ) :
    Close δ (fun a b => corrToDist (R a b)) (fun a b => corrToDist (S a b)) := by
  intro a b
  show |corrToDist (R a b) - corrToDist (S a b)| ≤ δ
  rw [corrToDist_isometry]
  exact h a b

/-- **Corollaire de bout en bout du pipeline.**
Une perturbation d'au plus `δ` de la matrice de corrélation estimée (bruit
technique, effet de lot, variabilité d'échantillonnage) déplace l'instant
d'apparition de tout simplexe d'au plus `δ`. -/
theorem pipeline_stability {δ : ℝ} {R S : Dissim V}
    (h : ∀ a b : V, |R a b - S a b| ≤ δ)
    {σ : Finset V} (hσ : σ.Nonempty) :
    |ripsValue (fun a b => corrToDist (R a b)) σ hσ
     - ripsValue (fun a b => corrToDist (S a b)) σ hσ| ≤ δ :=
  ripsValue_lipschitz (corrToDist_close h) hσ

/-! ############################################################################
    §5bis. LES DEUX AUTRES CONVERSIONS : UNE ADMISSIBLE, UNE À REJETER
    ############################################################################

    Cette section remplace une affirmation en prose de la version 1 du manuscrit
    (« la racine dégrade la constante en O(sqrt ε) ») par deux énoncés
    démontrés : l'un négatif, l'autre quantitatif et optimal.
    ############################################################################ -/

/-- Conversion alternative admissible : `d = 1 - |ρ|`, qui traite l'anti-
corrélation comme une proximité. -/
def corrToDistAbs (r : ℝ) : ℝ := 1 - |r|

/-- `1 - |·|` est 1-lipschitzien : la conversion est donc admissible, au même
titre que `1 - ρ`, bien qu'elle ne soit pas une isométrie. -/
theorem corrToDistAbs_lipschitz (r s : ℝ) :
    |corrToDistAbs r - corrToDistAbs s| ≤ |r - s| := by
  unfold corrToDistAbs
  have e : (1 - |r|) - (1 - |s|) = -(|r| - |s|) := by ring
  rw [e, abs_neg]
  exact abs_abs_sub_abs_le_abs_sub r s

/-- **Résultat négatif.** La conversion par racine carrée n'admet AUCUNE
constante de Lipschitz sur `[0, ∞)` : pour tout `K > 0` il existe deux points
qui violent la borne. Le contre-emplacement est `x = 1/(4K²)`, `y = 0`, c'est-à-
dire le voisinage de la corrélation parfaite — exactement la région où vivent les
paires de gènes co-exprimés. -/
theorem sqrt_not_lipschitz (K : ℝ) (hK : 0 < K) :
    ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ K * |x - y| < |Real.sqrt x - Real.sqrt y| := by
  refine ⟨1 / (4 * K ^ 2), 0, by positivity, le_refl 0, ?_⟩
  have hx : (0 : ℝ) < 1 / (4 * K ^ 2) := by positivity
  have hval : Real.sqrt (1 / (4 * K ^ 2)) = 1 / (2 * K) := by
    rw [show (1 : ℝ) / (4 * K ^ 2) = (1 / (2 * K)) ^ 2 by field_simp; ring]
    exact Real.sqrt_sq (by positivity)
  rw [Real.sqrt_zero, sub_zero, sub_zero, hval,
      abs_of_pos hx, abs_of_pos (by positivity : (0:ℝ) < 1 / (2 * K))]
  have h4 : (0 : ℝ) < 4 * K := by linarith
  have h2 : (0 : ℝ) < 2 * K := by linarith
  have e : K * (1 / (4 * K ^ 2)) = 1 / (4 * K) := by field_simp
  rw [e]
  exact one_div_lt_one_div_of_lt h2 (by linarith)

/-- **Résultat quantitatif.** La racine est $\tfrac12$-höldérienne de constante
$1$ : une perturbation `ε` de l'entrée devient une perturbation `sqrt ε` après
conversion. La dégradation annoncée en version 1 est donc exactement de cet
ordre — et c'est une borne, pas une estimation. -/
theorem sqrt_holder_half {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.sqrt x - Real.sqrt y| ≤ Real.sqrt |x - y| := by
  -- Réduction au cas ordonné : l'énoncé est symétrique en x et y.
  have key : ∀ a b : ℝ, 0 ≤ b → b ≤ a →
      Real.sqrt a - Real.sqrt b ≤ Real.sqrt (a - b) := by
    intro a b hb hba
    have hab : 0 ≤ a - b := by linarith
    have e1 : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb
    have e2 : Real.sqrt (a - b) ^ 2 = a - b := Real.sq_sqrt hab
    have e3 : 0 ≤ Real.sqrt b * Real.sqrt (a - b) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hsq : a ≤ (Real.sqrt b + Real.sqrt (a - b)) ^ 2 := by nlinarith [e1, e2, e3]
    have hmono : Real.sqrt a ≤ Real.sqrt ((Real.sqrt b + Real.sqrt (a - b)) ^ 2) :=
      Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (by positivity)] at hmono
    linarith
  rcases le_total y x with h | h
  · rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ x - y)]
    exact abs_sub_le_iff.mpr ⟨key x y hy h, by
      have := Real.sqrt_le_sqrt h
      have := Real.sqrt_nonneg (x - y)
      linarith⟩
  · rw [abs_sub_comm x y, abs_of_nonneg (by linarith : (0:ℝ) ≤ y - x)]
    exact abs_sub_le_iff.mpr ⟨by
      have := Real.sqrt_le_sqrt h
      have := Real.sqrt_nonneg (y - x)
      linarith, key y x hx h⟩

/-! ############################################################################
    §6. ANNEXE — RÉFUTATION D'UNE HYPOTHÈSE ANTÉRIEURE
    ############################################################################

    Un brouillon antérieur affirmait le lemme suivant :

      « Si toute arête d'un graphe non orienté vérifie la contrainte de
        divisibilité stricte Sym², alors le graphe est acyclique (β₁ = 0). »

    Ce lemme était marqué `sorry` avec la mention « trivialement soluble ».
    Il est FAUX. La contrainte est locale à chaque arête et n'induit aucun ordre
    global cohérent sur un cycle non orienté. Contre-exemple minimal ci-dessous.
    ############################################################################ -/

/-- La contrainte « Sym² » du brouillon antérieur, transcrite littéralement. -/
def Sym2Lock (x y : ℕ) : Prop :=
  (x < y ∧ y % x = 0) ∨ (y < x ∧ x % y = 0)

/-- **Contre-exemple.** Les valeurs de résonance 1, 2, 4 sont deux à deux
verrouillées : le graphe induit est le triangle complet K₃.
Or β₁(K₃) = |E| − |V| + 1 = 3 − 3 + 1 = 1 ≠ 0.
La contrainte Sym² n'implique donc pas l'acyclicité, et le « théorème » de
disparition du biomarqueur qui en dépendait est sans contenu. -/
theorem sym2Lock_admits_triangle :
    Sym2Lock 1 2 ∧ Sym2Lock 2 4 ∧ Sym2Lock 1 4 :=
  ⟨Or.inl ⟨by norm_num, by norm_num⟩,
   Or.inl ⟨by norm_num, by norm_num⟩,
   Or.inl ⟨by norm_num, by norm_num⟩⟩

/-! ############################################################################
    §7. TÉMOINS DE NON-VACUITÉ
    ############################################################################

    Garde-fou méthodologique : un énoncé universellement quantifié dont les
    hypothèses sont insatisfiables est vrai et sans contenu. On exhibe donc des
    instances concrètes satisfaisant chaque hypothèse principale.
    ############################################################################ -/

section Nonvacuity

/-- Les hypothèses de `ripsValue_lipschitz` sont satisfiables de façon non
triviale : deux matrices distinctes, 0.5-proches. -/
example : Close (0.5 : ℝ) (fun _ _ : Fin 3 => (1 : ℝ)) (fun _ _ : Fin 3 => (1.2 : ℝ)) := by
  intro a b
  rw [abs_le]
  constructor <;> norm_num

/-- `RipsSimplex` est satisfiable de façon non triviale par un simplexe non vide. -/
example : RipsSimplex (fun _ _ : Fin 3 => (1 : ℝ)) 1 (Finset.univ : Finset (Fin 3)) := by
  intro a _ b _
  norm_num

/-- Et il existe une échelle à laquelle ce même simplexe n'est PAS présent :
la filtration est donc non constante. -/
example : ¬ RipsSimplex (fun _ _ : Fin 3 => (1 : ℝ)) 0 (Finset.univ : Finset (Fin 3)) := by
  intro h
  have := h 0 (Finset.mem_univ 0) 0 (Finset.mem_univ 0)
  norm_num at this

end Nonvacuity

/-! ############################################################################
    §8. CERTIFICATS D'AUDIT
    ############################################################################
    Chaque commande doit afficher exactement :
      'theorem X depends on axioms: [propext, Classical.choice, Quot.sound]'
    Toute autre entrée signale un axiome ajouté et invalide le certificat.
    ############################################################################ -/

#print axioms rips_shift
#print axioms rips_interleaving
#print axioms rips_interleaving_roundtrip
#print axioms ripsValue_le_iff
#print axioms ripsValue_lipschitz
#print axioms corrToDist_isometry
#print axioms pipeline_stability
#print axioms sqrt_not_lipschitz
#print axioms sqrt_holder_half
#print axioms corrToDistAbs_lipschitz
#print axioms sym2Lock_admits_triangle

end HoloAlg.TDA
