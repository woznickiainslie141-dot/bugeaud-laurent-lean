# Verification record

The 32 Lean files were rebuilt in a separate project directory with no prebuilt project modules. The pinned dependencies were available from a local cache. All checks below completed successfully.

| Item | Result |
|---|---|
| Lean | `leanprover/lean4:v4.35.0` |
| mathlib | `56a005855ea17e0b0958f73ec801ae140b0a1679` |
| Statement | `BLSpectrum.SpectrumProblem` |
| Imported proof | `BLSpectrum.bugeaud_laurent` |
| SHA-256 of `BLSpectrum/Statement.lean` after CRLF to LF normalization | `d019ec38567801e0a4101815a375f9e47d0a3945aefcdad575467093f93bcc30` |
| Root build and target type check | Passed |
| Axiom report for the final theorem | `propext`, `Classical.choice`, `Quot.sound` |
| Axiom reports for the 24 declarations listed in `scripts/stages.txt` | No axioms outside that set |
| Proof present in exported dependency closure | Yes |
| Axioms in exported dependency closure | `propext`, `Classical.choice`, `Quot.sound` |
| `leanchecker --from-export` | Passed |
| `leanchecker-paranoid --from-export` | Passed |

Both replay commands use programs from the pinned Lean toolchain. Readers can regenerate the export locally using the [reproduction instructions](README.md). The checks concern the stated proposition in Lean. They do not verify the literature review, the paper's individual informal steps or the separate Hausdorff dimension results.
