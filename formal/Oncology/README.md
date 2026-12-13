# Oncology and epigenetics Lean modules (copied from SocrateAI-Scientific-Oncology-Epigenetics)

Written by a language model (Claude); not human-checked. Each module is a copy of `lean/` in the Oncology repository at `origin/main` (`dda68f6`).

Verified 2026-12-13 with Lean `v4.34.1` and Mathlib `v4.34.1`: a scratch Lake project imported the Mathlib cache and compiled these modules in dependency order. Result: 10 of 10 compile (`DualModel`, `NetworkModel`, `OncoDSL/Core`, `OncoDSL/Data`, `OncoDSL/Examples`, `TopoStability_v2`, `TopoStability_v3`, `VerdictArithmetic`, `compat_v4341/*` (2 files)). The seven epigenetics modules (`Methylation*`, `ToySwitch`) are identical to `formal/Epigenetics/` and are not duplicated here.

Not copied: `TopoStability.lean` (v1). It does not compile on `v4.34.1`: lemma names changed in Mathlib (`Finset.not_mem_empty`, `div_lt_div_iff`) and one proof no longer closes. Its fix is an owner decision, since it changes a registered result's file.

Modules import `OncoDSL.*` relative to this folder, so the folder must be a Lean root (`formal/Oncology` as source root).
