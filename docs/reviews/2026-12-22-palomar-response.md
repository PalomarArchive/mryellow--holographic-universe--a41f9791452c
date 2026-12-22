# Response to the Palomar review of 2026-12-22

This is our working document: what we think of each point in
[`2026-12-22-palomar-review.md`](2026-12-22-palomar-review.md), and what we changed because of it.
The IDs come from that file.

**State (2026-12-23):** all eight comments are accepted, and the changes are in the commit that adds
this file. Nothing is resubmitted yet.

## Triage

None of the comments finds an error in a Lean proof. They concern what the prose claimed about the
proofs, and C8 the hypotheses of one theorem.

| ID | Requested change | Issue | Verdict | Resolution | Status |
|---|---|---|---|---|---|
| [C1](#c1-priority-claim) | RC2 (in part) | Priority claimed without a search | Accept | Claim removed; novelty stated as unknown | Done |
| [C2](#c2-second-derivative-or-coefficient) | RC1 | Second derivative called a coefficient | Accept | Named correctly, coefficient given too | Done |
| [C3](#c3-source-record) | RC2 | Paper recorded as background only | Accept | Source-based, `adapts` | Done |
| [C4](#c4-scope-of-the-blue-tilt-claim) | RC3 | Blue tilt proved for the ray spectrum, claimed for the brane | Accept | **New theorem** for the projected spectrum | Done |
| [C5](#c5-two-growth-laws) | RC4 | Two growth laws described as one | Accept | Both laws named and separated | Done |
| [C6](#c6-unit-weight-for-stable-modes) | RC4 | Unit weight presented as the exact evolution | Accept | **`cos²` law formalized** for a start from rest; P1 reopened | Done |
| [C7](#c7-exactly-for-k--k_j) | (none) | "Exactly for" reads as "if and only if" | Accept | Theorem no longer advertised; wording fixed | Done |
| [C8](#c8-zero-normalization) | (none) | Theorem allows `C = 0` | Accept | Theorem no longer advertised; index documented | Done |

## Decisions

The maintainer took these on 2026-12-22.

- **D1 (C4):** prove the projected theorem, and not only narrow the wording.
- **D2 (C6):** formalize the oscillating factor, and not only call unit weight a prescription.
- **D3 (not raised by the review):** state clearly that the authors did not claim a red tilt. See
  [Position of the original authors](#position-of-the-original-authors).

## Change to the compared statements

`comparator.json` had nine theorems and now has ten.

| Theorem | Change | Reason |
|---|---|---|
| `spectralIndex_thermalProjected_gt_one` | Added | C4 |
| `fluidGrowth_spec` | Added | C6 |
| `fluid_total_tilt` | Added | C5, C6 |
| `spectralIndex_jeansProjected_above` | Removed | C6, C7, C8: true only for the cutoff prescription |
| `tilt_budget` | Removed | C6: replaced by `fluid_total_tilt` |

The definitions `jeansGrowthExact` and `jeansProjected` are replaced by `fluidGrowth` and
`braneProjection` in the compared set. The projection of Eq. (48) is now one definition that both projected theorems use.

## Responses

### C1: priority claim

**Change.** The `original-proof` entry with "first presented in this formalization" is deleted from
`formalization.yaml`. The source note says that the extensions were derived for this project, that no
systematic literature search was made, and that whether they are new is unknown.

### C2: second derivative or coefficient

**Change.** The abstract calls `(10ζ(5) − ζ(3))/(16π²)` the second derivative at `κ = 0`. The
docstring of `mRay_second_order` does too, and gives the coefficient of `κ²` as half of it,
`(10ζ(5) − ζ(3))/(32π²)`. The Lean statement was correct and did not change.

### C3: source record

**Change.** The paper is now the source, with `relationship: adapts`. There is no `original-proof`
entry, because Palomar does not allow the two together. The note separates what comes from the paper,
what is formalized from it, and what was derived here. The type is `paper`: the old `article` is not
in Palomar's list.

**Two corrections beyond the review.**

- The paper states the closed form `15ζ(5)/π²`, not only `≈ 1.576`. Our metadata gave the closed form
  as this project's result. It now credits the paper. What we add is the proof and the bounds.
- The definition of `M(κ)` is Eq. (44) of the paper. We cited Eq. (46), which is its value at small
  `κ`. This is fixed in the Challenge, the metadata, the library and the docs.

### C4: scope of the blue-tilt claim

**Change.** `Projection.lean` proves the claim for the spectrum of Eq. (48):

- `spectralIndex_thermalProjected_gt_one`: `C · ∫ (1 + x²)⁻² M(k√(1 + x²)/s) dx` has `n_s > 1` at
  every `k > 0`, for `C ≠ 0` and `s > 0`.
- `ObsData.not_fits_thermalProjected`: so it fits no release with `n_s < 1`.
- `ObsData.not_fits_cascade_projected`: linear cascading gravity (P2) after the projection. P2 had the
  same gap.

The ray theorem stays in the compared set, described as the spectrum before the projection.

**Limit that remains.** `M` is the thermal part, without the vacuum term, as in the paper. The
Challenge, the abstract and the scope note say so.

### C5: two growth laws

**Change.** The Challenge header and the metadata list two laws: (a) the unprojected exponential law
`e^{2τ√(1 − y²)}`, used only for the running identity, and (b) linear growth from rest, used only for the total tilt. The
total tilt is that of the growth factor projected alone, without the thermal factor `M`, and the text
says so.

### C6: unit weight for stable modes

**Change.** `JeansFluid.lean` uses the solution of the fluid equation from rest, `cosh²(τ√(1 − z²))` for `z ≤ 1` and
`cos²(τ√(z² − 1))` for `z > 1`:

- `fluidGrowth_spec`: it is `δ(τ)²` for the unique solution of `δ̈ = (1 − z²)δ` from rest.
- `fluidProjected_zero`, `tendsto_fluidProjected_atTop`: the growth-only brane spectrum goes from `(π/2)cosh²τ`
  to `π/4`, for `τ ≠ 0`.
- `tendsto_integral_spectralIndex_fluid`: the total tilt is exactly `−ln(2 cosh²τ)`, for `τ ≠ 0`.
- `fluid_drop_lt`: for `τ ≠ 0`, at every `k ≥ k_J` the spectrum has already fallen by more than `cosh²τ`.

The old law is renamed `jeansGrowthCutoff`. It stays in the library, labelled as a prescription, and
is not advertised.

**Reassessment of P1** (`phenomenology/p1_jeans/`, numerical):

| Claim before | Now |
|---|---|
| The total tilt is at most `2 ln cosh τ` | True for the prescription. From rest, the growth alone has `ln(2 cosh²τ)` in total |
| `n_s = 1` above the Jeans scale | True for the prescription only |
| A narrow, tuned window just below `k_J` fits `n_s` and `α_s` | Not from rest: that point has `χ² ≈ 540`, and the best point found has `χ² ≈ 36` |
| P1 is ruled out at linear order | **Withdrawn: P1 is open.** The verdict depends on how the modes start. From sound waves, `n_s`, `α_s` and a range benchmark can each be within 2σ (near `τ ≈ 0.25`, `k ≈ 5.3k_J`), for the growth alone. That is a diagnostic, not a fit to the data |

### C7: "exactly for k > k_J"

**Change.** The theorem is about the cutoff prescription and is no longer advertised. Where the docs
still cite it, they say "`n_s` is exactly 1 whenever `k > k_J`".

### C8: zero normalization

**Change.** The theorem is no longer advertised. Its library docstring says what `C = 0` means. Every
compared theorem about a spectral index now has `C ≠ 0`. The Challenge defines the index as
`1 + d ln|P|/d ln k`, for `P(k) ≠ 0`, and says that a power spectrum has `C > 0`.

## Position of the original authors

The review did not raise this, but C4 touches it. Some of our wording implied that the paper claimed,
or expected, a red tilt from its own model. It did not:

- Sec. 4 says that the deviation from scale invariance "is not predicted in our simple model".
- Sec. 5 calls the simple model already ruled out for that reason. It offers cascading gravity and a
  residual Jeans instability as possible origins of the tilt, and defers both calculations.

Wrong statements that are now removed:

- `Challenge.lean`: the paper "attributes the observed red tilt to higher-order corrections", and
  those corrections "tilt the spectrum the wrong way".
- `formalization.yaml`: the blue-tilt theorem "contradicts the paper's expectation".
- `README.md`: "The next order makes it worse" and "The paper's two proposed fixes fail".

The Challenge, the abstract, the README, `NOTE.md` and `TESTABILITY.md` now present the model as a
starting point that needs an extension. Our results say what the starting point gives, and test the
suggestions.

## Second review, before resubmission

We had the uncommitted changes reviewed by a second automated reviewer (Codex, `gpt-6.2-sol`, high
effort, read-only), with the Palomar review as input, in several rounds. The first round found no error in the ten compared statements. It found that the prose
claimed more than they say:

| ID | Finding | Change |
|---|---|---|
| B1 | The Jeans total tilt is that of the growth alone, without `M` | Said so in the Challenge, the metadata and the docs |
| B2 | "7σ or more" was claimed for a region that was only sampled | Replaced by a search, reported as finite |
| B3 | The start from rest is an assumption, so P1 is not ruled out | Start from sound waves added to the script, tests and note. P1 reopened |
| B4 | "No local extension works" is more than the theorem says | P4 is described by its hypotheses: a sum of power laws with a sign condition |
| B5 | The abstract omitted `τ ≠ 0` | Added there and in the summaries |
| S1 | The thermal tilt on the brane is `0.074κ²`, not `0.037κ²` | Corrected |
| S2 | Accuracy of the quadrature not shown | Best points refined and checked against a finer grid |
| S3 | `n_s` and `α_s` came from different Planck fits | Both from ΛCDM + running |
| S4 | P1's falsification criterion covered `n_s` only | Now the full spectrum, in a likelihood |
| S5 | "The law is the unique solution" | It is the square of the unique solution from rest |
| S6 | The projected cascade result was stated as `n_s > 1` | Stated as what is proved: no fit to `n_s < 1` |
| S7 | The bound on an extra factor holds before the projection | Said so |
| S8 | The thermal gas is in the bulk, not on the brane | Corrected |

The second round found further problems, most of them in the first set of changes:

| Finding | Change |
|---|---|
| The new search kept one candidate per `τ` and missed points that match all three benchmarks | It now keeps several branches. The conclusion for the start from sound waves changed from "does not match the range" to "can match it" |
| The range benchmark was called a measurement, and left out the running | Constructed from the ΛCDM + running fit, and described that way |
| `NOTE.md` still said that no extension gives the observed spectrum | Corrected |
| The sound-wave start is an assumed ensemble, and its tilt comes from stable modes | Said so |
| Unit weight can arise from another initial state | "Not a solution" replaced by "not the evolution from rest" |
| The growth changes the amplitude, so Eq. (49) has to be refitted | Said so |
| P4's motivation from analytic spectra is not a proof | Said so |

The third round had no blocking finding:

| Finding | Change |
|---|---|
| A `χ²` threshold for three numbers that are not independent has no confidence level, and it hid a deviation of 2.2σ | Each of the three deviations is now tested on its own |
| The tuning width was wrong when no crossing was bracketed | Rewritten. The distances below and above are given separately |
| Narrow minima could be missed (found while fixing this) | The scans are now interpolated finely |
| `drop` had lost support for the cutoff law | Restored |
| One sentence in `NOTE.md` on a single red power, and two on `T_b/M₅`, needed conditions | Added |

The fourth round had one finding, which changes no result:

| Finding | Change |
|---|---|
| The tuning width was infinite when the crossing was just inside the search distance | Fixed, with a test on both sides of the boundary |

The fifth round raised nothing further.

## Checks

| Check | Result |
|---|---|
| `lake build`, with the axiom audit | Pass |
| `scripts/check-lean-sources.py` | Pass |
| `scripts/check_ledger.py` | Pass: 43 modules, 0 problems |
| `phenomenology/tests/test_golden.py` | Pass: 18 tests, 8 of them new |
| `scripts/verify-comparator.sh` | Pass: the con-ron, NanoDa and Lean kernels accept the solution |

## Next steps

Submit the corrected commit as a new submission, with the Palomar ID blank.

The maintainer decided on 2026-12-22 to publish `docs/reviews/`, to be open about how feedback is
handled. The files leave out anything that identifies the submission.

## Change log

| Date | IDs | Commit | Change |
|---|---|---|---|
| 2026-12-22 | all | (none) | Review recorded and triaged |
| 2026-12-22 | all | the commit that adds this file | D1–D3 taken; all changes above made |
| 2026-12-23 | C4–C6 | the commit that adds this file | Second review finished after five rounds; P1 reopened |
