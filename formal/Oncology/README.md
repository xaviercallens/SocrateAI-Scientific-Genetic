# Oncology and epigenetics Lean modules (copied from SocrateAI-Scientific-Oncology-Epigenetics)

Written by a language model (Claude); not human-checked. Each module is a copy of `lean/` in the Oncology repository at `origin/main` (`dda68f6`).

Verified 2026-12-13 with Lean `v4.34.1` and Mathlib `v4.34.1`: a scratch Lake project imported the Mathlib cache and compiled these modules in dependency order. Result: 11 of 11 compile (`DualModel`, `NetworkModel`, `OncoDSL/Core`, `OncoDSL/Data`, `OncoDSL/Examples`, `TopoStability`, `TopoStability_v2`, `TopoStability_v3`, `VerdictArithmetic`, `compat_v4341/*` (2 files)). The seven epigenetics modules (`Methylation*`, `ToySwitch`) are identical to `formal/Epigenetics/` and are not duplicated here.

`TopoStability.lean` (v1) is now included after a proof repair for `v4.34.1` (renamed lemmas and three proof steps; statements unchanged; Oncology PR #448). It compiles with exit 0.

Modules import `OncoDSL.*` relative to this folder, so the folder must be a Lean root (`formal/Oncology` as source root).
