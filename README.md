[![](logo.svg)](https://axiommath.ai/)

# PrimeGapsLib

Public Lean library for formalizations related to prime gaps, maintained by Axiom Math.

## Dependencies

The Lean 4.33.1 build depends on a
[module-compatible PrimeNumberTheoremAnd fork](https://github.com/kimihiro64/PrimeNumberTheoremAnd/commit/0f15a38c619298b5cd786d39a84dd4bb8997324c)
(based on the [original project](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd)) and on the
[formalization of the Bombieri--Vinogradov theorem](https://github.com/kimihiro64/bombieri-vinogradov/commit/afbcbb5959ad22f86ede6b3a53d5d396142fd32b).

## Structure

* [PrimeGaps](PrimeGaps/): the main library combining [PrimeGapsTheory](PrimeGapsTheory/) and [PrimeGapsCert](PrimeGapsCert/).
* [PrimeGapsTheory](PrimeGapsTheory/): the main formalization excluding large numerical computations, which builds quickly.
* [PrimeGapsCert](PrimeGapsCert/): large numerical computations that might take a long time to build.

## Main Results

1. Unconditionally, prime gaps are at most 246 infinitely often, located in [PrimeGaps.Unconditional246](PrimeGaps/Unconditional246.lean).
2. The exact Bombieri--Vinogradov theorem consumed by the bounded-gap proof is exposed as `bombieriVinogradov` in [PrimeGaps.Unconditional246](PrimeGaps/Unconditional246.lean).
3. The original conditional 246 result remains in [PrimeGaps.Bounded246](PrimeGaps/Bounded246.lean).
4. The Bombieri--Vinogradov theorem implies prime gaps bounded by 600 infinitely often, located in [PrimeGapsTheory.Endgame.Main](PrimeGapsTheory/Endgame/Main.lean).
5. The Bombieri--Vinogradov theorem and existence of the numerical certificate imply prime gaps bounded by 246 infinitely often, located in [PrimeGapsTheory.Gap246.Endgame.Main](PrimeGapsTheory/Gap246/Endgame/Main.lean).

Formal challenge files for the original conditional components are described in [§Comparator](#comparator).

## Comparator

A formal challenge that is self-contained and only depends on Mathlib is located in [Comparator.Challenge](Comparator/Challenge.lean). It contains the conditional 246-gap theorem with `sorry` as proof. The imported Bombieri--Vinogradov formalization has its own separately checked Palomar Challenge/Solution boundary; [PrimeGaps.Unconditional246](PrimeGaps/Unconditional246.lean) composes that theorem with this repository's conditional result.

This repository can be verified against the formal challenge with the Lean comparator on a Linux machine. First, follow the instructions in https://github.com/leanprover/comparator to install `comparator`. Then, run the following command:
```
lake env comparator Comparator/comparator.json
```
Beware that this can take hours.

The conditional 600-gap and certificate-to-246 proofs compile much faster, so we also included a formal challenge for them in [Comparator.ChallengeFast](Comparator/ChallengeFast.lean). To verify this repository against this challenge file, run the following command:
```
lake env comparator Comparator/comparator_fast.json
```
This should only takes minutes.
