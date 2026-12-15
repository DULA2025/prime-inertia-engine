# Certificate atlas: which L-functions decide Artin's conjecture at finite height (round B5)

Prepared for Dula, 2026-12-15. Pre-registration: `PREREGISTRATION_certificate_atlas.md`, written before any code ran.
Results and deviations are appended there.

## The frame

No computation can settle Artin's conjecture in general. The known general route is automorphy, and the even
icosahedral case, which includes the conductor-1951 field, is open.

This round takes the method that worked for the 1951 field and asks what it becomes for every field with a given
Galois group:
1. Zeros of Dedekind zeta functions give the candidate points.
2. A second test is run at those candidates.
3. Turing's method shows the candidate list is complete.

It also asks where the method must stop. The answers are group theory plus integer programming, so they hold for
every number field with that Galois group.

## What was computed

**Groups (12).**
- A₅ = PSL(2,5), PSL(2,7), PSL(2,8), PSL(2,11), PSL(2,13), PSL(2,17);
- SL(2,5), SL(2,7), SL(2,13), SL(2,17);
- S₅ and A₆.

**Pole-capable characters.** These are the 76 characters that the Heilbronn constraints from proper subgroups allow to
have a pole: 51 irrational and 25 rational.

**Witness W.** The cheapest set of Dedekind zetas ζ_{L^K} such that every possible pole of L(s, χ) sits at a zero of
one of them beyond the zeros of ζ.
- Cost is lexicographic: the smallest largest degree, then the smallest total degree, where the degree of ζ_{L^K}/ζ
  is [G:K] − 1.
- These zeros are the candidates of the 1951 round, now for any field with group G.

**Galois-blind events.** These are the generic points where all Dedekind zetas together cannot tell a pole from no
pole: a simple zero of one L(s, χ_j), and nothing else vanishing. At a blind event a second, non-Dedekind test is
unavoidable.

**Full certificate F.** The cheapest set of Dedekind zetas and Hecke L-functions that decides every generic event.
Hecke L-functions here are L(s, ψ, L/L^H) for covered subgroups H.

**Control C0** passed: the constraint rows reproduce B3's depths exactly for all 9 B3 groups.

## Score: 1 of 6 held

| # | Prediction | Verdict | What happened |
| --- | --- | --- | --- |
| A1 | A₅ control (5 parts) | **Failed**, part 4 | Parts 1, 2, 3 and 5 held. W(χ₄) is empty, not {ζ_{L^{A₄}}}: a pole of L(χ₄) = ζ_{L^{A₄}}/ζ can only sit at a zero of ζ. The hand derivation missed this; the code was right. |
| A2 | Every irrational pole-capable character has a blind event | **Held** | 51 of 51, with a median of 8 blind events (range 1 to 10). As a check, no rational character has one. |
| A3 | Minimal witnesses also cover simple zeta zeros | **Failed** | 27 of 76 do not. 13 are rational characters with W = ∅, whose poles can only sit at zeros of ζ. The other 14 include PSL(2,7) 3a/3b and PSL(2,13) 12a–c. |
| A4 | The Borel field is in every minimal witness of irrational non-faithful characters | **Failed** | Holds for q ≤ 11 (13 of 33). For q = 13 and 17 the witness is the unipotent field plus a dihedral one. |
| A5 | Faithful characters need an odd-order field; W(2a) of SL(2,5) has degree 23 | **Failed**, part 2 | Part 1 held for all 18 faithful characters. W(2a) is the degree-40 field (degree 39), not the degree-24 one. |
| A6 | One Hecke L-function always completes the certificate | **Failed** | 19 of 51. The rest need 2 or 3. |

**Rigor.**
- All 76 witness certificates are exact: the linear relaxation is infeasible.
- 62 of the 76 full certificates are exact, and 14 hold for integers only (box 1000).
- Every search converged.

**Deviations.**
1. Scoring continued after A1 failed, because the failure was traced to the prediction, not the code.
2. The three largest groups used a faster exact search, listing at most 8 optimal sets instead of 64.

![Certificate atlas](certificate_atlas.png)

**Figure.** (a) The largest degree in the cheapest Dedekind witness for each pole-capable character: red irrational,
grey rational, squares faithful characters of SL(2,q). Black bars mark the whole field's ζ_L/ζ, the function in
Stark's criterion. The 13 characters with an empty witness are left out. (b) The 76 pole-capable characters by
group:
- characters that Dedekind zetas decide (rational);
- irrational characters whose cheapest full certificate needs one Hecke L-function;
- irrational characters that need two or more.

## Main findings

### 1. Dedekind zetas never decide an irrational character (A2)

Every one of the 51 irrational pole-capable characters is Galois-blind somewhere. The reason is structural:
- Dedekind zetas see only rational characters, so they record the sum of the orders over each Galois orbit.
- A pole of L(s, χ) can therefore be offset by a zero of a conjugate L(s, χ^σ), and no Dedekind zeta notices.
- In 147 of the 324 blind events, a specific conjugate is forced to vanish. In the others, any of several
  conjugates (orbits of size 3) or one of several other characters could carry the zero.

### 2. The 1951 recipe was the forced one

For ρ₃ of A₅:
- The cheapest witness is exactly {ζ_{F₅}, ζ_{F₆}}, the quintic and sextic fields, of degrees 4 and 5.
- The blind points are exactly the zeros of L(χ₄) and L(χ₅). There a pole must hide behind a zero of L(ρ₃′).
- That is the test run in the 1951 rounds (L(ρ₃′) ≠ 0 at all 316 candidates below height 30). The method was not
  just one choice among many: it is the cheapest one available, and its second stage cannot be avoided.

### 3. The 2-dimensional icosahedral case

The faithful 2a of SL(2,5) is the open even case. For it:
- The cheapest Dedekind witness is the field of degree 40 fixed by C₃ (degree 39). Every witness needs an odd-order
  subgroup, because even-order subgroups contain −1 and cannot see faithful characters.
- The blind points are the zeros of L(χ₄ₐ) and L(χ₆ₐ), where a pole must hide behind a zero of the conjugate 2b.
- The cheapest full certificate uses two Hecke L-functions: one of degree 12 from C₁₀, and one of degree 10 induced
  from a 2-dimensional character of the binary tetrahedral subgroup 2T. The second is entire by Langlands–Tunnell.

### 4. Witness sizes

For the 63 characters with a nonempty witness, the median total degree is 11% of the degree of ζ_L/ζ, with a range
of 0.8% to 100%.

The extreme is SL(2,17) 16a–c, faithful cuspidal characters, whose only Dedekind witness is ζ_L itself. The full
certificate there is much smaller, with largest degree 272.

### 5. Post hoc: one Hecke L-function whose simple zeros rule out a pole

This was not registered; it was found after scoring.

**Question.** For each character and each single L-function P, what is the smallest order of P at a pole that the
constraints allow?

**Answer.** 26 of the 76 characters have a P whose order at a pole is forced above every multiplicity in P.
- A pole of order k forces a zero of P of order at least m·k, with m between 5/4 and 3, and at least 2 when k = 1.
- In 25 of the 26, P is multiplicity-free.
- Each has an exact rational certificate.

**Consequence.** For these characters, Stark's criterion has a far smaller substitute:

> Stark: L(s, χ) is holomorphic where ζ_L has at most a simple zero.
>
> Here: L(s, χ) is holomorphic where P has at most a simple zero.

Stark's criterion fails at every zero of every L(s, χ_j) with χ_j(1) ≥ 2. P's criterion holds at every generic zero.

**Pattern.** The pattern is exact in the half-principal characters: all 14 of degree (q+1)/2, across A₅, SL(2,5),
SL(2,7), PSL(2,13), SL(2,13), PSL(2,17) and SL(2,17). In every case:
- P = Ind λ′ is induced from a character of the unipotent subgroup U (U × {±1} in SL), with degree (q² − 1)/2;
- the certificate is Ind λ′ + 2χ = Ind λ + Ind_B μ, where Ind_B μ = χ + χ′ is the B4-3 identity.

No half-discrete character has such a P.

**For A₅.** The certificate reads, with L^{C₅} the degree-12 field:

L(s, λ′, L^{C₅}) = L(ρ₃′) L(χ₄) L(χ₅), while L(s, λ, L^{C₅}) = L(ρ₃) L(χ₄) L(χ₅) and L(s, sgn, L^{D₁₀}) = L(ρ₃) L(ρ₃′)
are entire.

Adding orders gives ord L(s, λ′, L^{C₅}) ≥ −2 ord L(s, ρ₃). So a pole of L(s, ρ₃) of order k forces a zero of order at
least 2k of one degree-12 Hecke L-function. This holds for every A₅-extension.

**Why it may hold for every odd q.** The ingredients are standard for SL(2,q):
- the Gelfand–Graev characters Ind_U λ are multiplicity-free;
- Ind_U λ and Ind_U λ′ differ only by swapping members of the half pairs;
- the two half pairs have opposite central characters.

That points to a theorem for every odd q. It is a candidate, not a result, until a prospective round tests it.

## The atlas

Conjugate characters with identical results are merged. Probe labels:
- ζ[K] is the Dedekind zeta of the field fixed by K;
- L[H,ψd] is a Hecke L-function induced from a degree-d character of H;
- B: marks the Borel subgroup;
- G*n* is a group of order n.

| Group | Characters | Kind | Witness W (largest/total degree) | Blind events | Cheapest full certificate F (largest/total) | Single L-function criterion (degree) |
| --- | --- | --- | --- | --- | --- | --- |
| PSL(2,5) | 3a, 3b | irrational | ζ[B:D10] + ζ[A4] (5/9) | 2 | L[C5,ψ1] (12/12) | L[C5,ψ1] (12) |
| PSL(2,5) | 4a | rational | ∅ | 0 | ζ[A4] (4/4) | ζ[C5]/ζ (11) |
| S5 | 1b | rational | ζ[A5] (1/1) | 0 | ζ[A5] (1/1) | ζ[C6]/ζ (19) |
| S5 | 4a | rational | ζ[A5] (1/1) | 0 | ζ[A5] + L[S4,ψ1] (5/6) | ζ[C5]/ζ (23) |
| S5 | 4b | rational | ∅ | 0 | ζ[S4] (4/4) | – |
| S5 | 5a | rational | ∅ | 0 | L[S4,ψ1] (5/5) | – |
| S5 | 5b | rational | ζ[A5] (1/1) | 0 | ζ[S4] + ζ[A5] (4/5) | L[C6,ψ1] (20) |
| SL(2,5) | 2a, 2b | irrational, faithful | ζ[C3] (39/39) | 2 | L[C10,ψ1] + L[2T,ψ2] (12/22) | – |
| SL(2,5) | 3a, 3b | irrational | ζ[B:Dic20] + ζ[2T] (5/9) | 2 | L[C10,ψ1] (12/12) | L[C10,ψ1] (12) |
| SL(2,5) | 4a | rational, faithful | ζ[C5] (23/23) | 0 | L[2T,ψ2] + L[Dic20,ψ1] (10/16) | – |
| SL(2,5) | 4b | rational | ∅ | 0 | ζ[2T] (4/4) | ζ[C10]/ζ (11) |
| PSL(2,7) | 3a, 3b | irrational | ζ[D8] + ζ[B:G21] (20/27) | 3 | ζ[A4] + L[C7,ψ1] + L[G21,ψ1] (24/45) | – |
| PSL(2,7) | 6a | rational | ∅ | 0 | ζ[S4] (6/6) | – |
| SL(2,7) | 3a, 3b | irrational | ζ[B:G42] + ζ[Dic16] (20/27) | 3 | ζ[2O] + L[C14,ψ1] + L[G42,ψ1] + L[2O,ψ1] (24/45) | – |
| SL(2,7) | 4a, 4b | irrational, faithful | ζ[C3] (111/111) | 3 | L[C14,ψ1] (24/24) | L[C14,ψ1] (24) |
| SL(2,7) | 6a, 6b | irrational, faithful | ζ[C7] (47/47) | 1 | L[G42,ψ1] + L[2O,ψ2] (14/22) | – |
| SL(2,7) | 6c | rational | ∅ | 0 | ζ[2O] (6/6) | – |
| A6 | 5a, 5b | rational | ζ[A5] (5/5) | 0 | ζ[A5] (5/5) | L[S4,ψ1] (15) |
| A6 | 8a, 8b | irrational | ζ[D10] + ζ[A4] (35/64) | 6 | L[C5,ψ1] + L[G36,ψ1] (72/82) | – |
| A6 | 9a | rational | ∅ | 0 | ζ[G36] (9/9) | – |
| PSL(2,8) | 7a, 7b, 7c | irrational | ζ[C9] + ζ[B:G56] (55/63) | 8 | L[C9,ψ1] (56/56) | L[C9,ψ1] (56) |
| PSL(2,8) | 7d | rational | ζ[C9] + ζ[B:G56] (55/63) | 0 | L[C9,ψ1] (56/56) | L[C9,ψ1] (56) |
| PSL(2,8) | 8a | rational | ∅ | 0 | ζ[B:G56] (8/8) | ζ[C9]/ζ (55) |
| PSL(2,11) | 5a, 5b | irrational | ζ[B:G55] + ζ[A4] + ζ[A5] (54/75) | 5 | L[C11,ψ1] + L[D12,ψ1] (60/115) | – |
| PSL(2,11) | 10a | rational | ζ[B:G55] + ζ[A4] + ζ[A5] (54/75) | 0 | ζ[B:G55] + L[G55,ψ1] + L[G55,ψ1] (12/35) | – |
| PSL(2,11) | 10b | rational | ζ[A5] (10/10) | 0 | ζ[A5] (10/10) | – |
| PSL(2,11) | 11a | rational | ∅ | 0 | ζ[B:G55] (11/11) | – |
| PSL(2,13) | 7a, 7b | irrational | ζ[C13] + ζ[D14] (83/160) | 6 | L[C13,ψ1] (84/84) | L[C13,ψ1] (84) |
| PSL(2,13) | 12a, 12b, 12c | irrational | ζ[C13] + ζ[D14] (83/160) | 8 | L[C7,ψ1] + L[G78,ψ1] (156/170) | – |
| PSL(2,13) | 13a | rational | ∅ | 0 | ζ[B:G78] (13/13) | – |
| SL(2,13) | 6a, 6b | irrational, faithful | ζ[C7] (311/311) | 6 | L[C26,ψ1] + L[Dic28,ψ1] (84/162) | – |
| SL(2,13) | 7a, 7b | irrational | ζ[C26] + ζ[Dic28] (83/160) | 6 | L[C26,ψ1] (84/84) | L[C26,ψ1] (84) |
| SL(2,13) | 12a, 12b, 12c | irrational, faithful | ζ[C13] + ζ[C3] (727/894) | 8 | L[C14,ψ1] + L[C26,ψ1] + L[C26,ψ1] (156/324) | – |
| SL(2,13) | 12d, 12e, 12f | irrational | ζ[C26] + ζ[Dic28] (83/160) | 8 | L[C14,ψ1] + L[G156,ψ1] (156/170) | – |
| SL(2,13) | 13a | rational | ∅ | 0 | ζ[B:G156] (13/13) | – |
| PSL(2,17) | 9a, 9b | irrational | ζ[C17] + ζ[D18] (143/278) | 8 | L[C17,ψ1] (144/144) | L[C17,ψ1] (144) |
| PSL(2,17) | 16a, 16c, 16d | irrational | ζ[C17] + ζ[D18] (143/278) | 10 | L[C9,ψ1] + L[G136,ψ1] + L[G136,ψ1] (272/308) | – |
| PSL(2,17) | 16b | rational | ζ[D34] + ζ[S4] (101/172) | 0 | ζ[S4] + L[G136,ψ1] ×3 (101/155) | – |
| PSL(2,17) | 17a | rational | ∅ | 0 | ζ[B:G136] (17/17) | – |
| SL(2,17) | 8a, 8b | irrational, faithful | ζ[C9] (543/543) | 8 | L[C34,ψ1] + L[Dic36,ψ1] (144/280) | – |
| SL(2,17) | 9a, 9b | irrational | ζ[C34] + ζ[Dic36] (143/278) | 8 | L[C34,ψ1] (144/144) | L[C34,ψ1] (144) |
| SL(2,17) | 16a, 16b, 16c | irrational, faithful | ζ[1] (4895/4895) | 10 | L[C18,ψ1] + L[C34,ψ1] ×2 (272/560) | – |
| SL(2,17) | 16d | rational, faithful | ζ[C3] (1631/1631) | 0 | L[C34,ψ1] ×2 + L[G136,ψ1] + L[Dic36,ψ1] + L[2O,ψ2] (204/664) | – |
| SL(2,17) | 16e, 16f, 16g | irrational | ζ[C34] + ζ[Dic36] (143/278) | 10 | L[C18,ψ1] + L[G272,ψ1] ×2 (272/308) | – |
| SL(2,17) | 16h | rational | ζ[Dic68] + ζ[2O] (101/172) | 0 | ζ[2O] + L[G272,ψ1] ×3 (101/155) | – |
| SL(2,17) | 17a | rational | ∅ | 0 | ζ[B:G272] (17/17) | – |

## What this means for the conductor-1951 field

**The route we ran is the cheapest Dedekind route.** Its second stage, L(ρ₃′) ≠ 0 at the candidates, cannot be
avoided.

**The unconditional single-L-function route is out of reach.** That route checks that L(s, λ′, L^{C₅}) has only simple
zeros. Its conductor is 1951^{2+4+4} = 1951^10. Reaching height 30 would need about √N·(T/2π)^6 ≈ 3·10²⁰ Dirichlet
coefficients, against the 1.7·10⁹ used in the height-30 run.

**Degree is not the practical cost here.** Each Hecke probe drags in the conductors of all its constituents.

## Limits

- **Cost proxy.** Cost is measured by degree. Conductors decide the real cost and depend on the field.
- **Coverage.** 12 groups: PSL(2,q) and SL(2,q) up to q = 17, plus S₅ and A₆.
- **Generic events only.** Only simple zeros of a single L-function are covered. A point where zeros coincide needs
  its own check, and the code can run that check per point.
- **Covered subgroups.** The 2-dimensional characters of solvable subgroups are taken as covered, by
  Langlands–Tunnell.
- **Integer certificates.** These use a box |n| ≤ 40. The linear relaxation makes 76 of 76 witnesses and 62 of 76
  full certificates exact.
- **Novelty.** Checked by a quick literature search only:
  - Foote, "Nonmonomial characters and Artin's conjecture" (1990);
  - Bhakta, "Virtual characters on L-functions" (arXiv 1807.09921);
  - Hu, Kaneko, Martin and Schildkraut, "Order of zeros of Dedekind zeta functions" (arXiv 2107.03269);
  - Booker (2006).

  None of these tabulates minimal witness sets or Galois blindness.

## Suggested next round (B6)

**What to pre-register.** Test the half-principal identity prospectively on groups outside this atlas:

Ind_{U′} λ′ + 2χ = Ind_{U′} λ + Ind_B μ

- the groups: SL(2,q) for q = 9, 11, 19, 23, 25, 27, and PSL(2,q) where the pair is non-faithful;
- each with a proof sketch via Gelfand–Graev characters.

**What it would give.** If the identity holds, a theorem for every odd q: a pole of a half-principal Artin
L-function forces a double zero of one multiplicity-free Hecke L-function of degree (q² − 1)/2. Its first instance is
ρ₃ of A₅, the 1951 case.

## Files

- `PREREGISTRATION_certificate_atlas.md`: predictions, results, deviations, post-hoc section.
- `atlas_characters.csv`: one row per character, with witness, blind events, full certificate and rigor.
- `atlas_blind_events.csv`: 324 blind events, each with an example pole configuration and the forced partners.
- `atlas_single_probe.csv`: the single-L-function criteria, with exact certificates.
- `atlas_probes.csv`: probe libraries.
- `atlas_group_summary.csv`: per-group counts.
- `certificate_atlas.png`: the figure.
- `atlas_kernels.py`, `atlas_driver.py`: code. The group machinery is reused from rounds B3/B4.
