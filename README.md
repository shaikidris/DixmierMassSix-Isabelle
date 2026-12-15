# The rank-one Dixmier conjecture for elements of mass at most six

This Isabelle/HOL development proves that, over every field of characteristic zero,
elements `P` and `Q` of the first Weyl algebra satisfying `QP - PQ = 1` generate
that algebra if `P` has at most six nonzero homogeneous components for
`deg X = 1` and `deg Y = -1`. Mass counts occupied grades, rather than PBW
monomials. Neither element has a degree bound, and `Q` has no mass bound.

## Main theorem

The public theorem is [`Dixmier_Mass_Six.mass_six_generation`](Dixmier_Mass_Six.thy). It directly uses
`GGV_Mass_Six_Assembly.massSixGeneration`, whose hypotheses are the two
Weyl-carrier memberships, the commutator identity, and the mass bound on `P`.
The Newton and companion structural inputs used by its proof are proved inside
the development. This result does not settle the unrestricted rank-one
Dixmier conjecture.

## Release candidate

[Version 1.0.0-rc1](https://github.com/shaikidris/DixmierMassSix-Isabelle/tree/v1.0.0-rc1)
contains the frozen v7 source files. The submission to the Archive of Formal
Proofs (AFP) is under review. The revised entry awaits a successful AFP
server build and an editorial decision.

The local build used Isabelle2026 and the AFP snapshot of 12 December 2026.
It generated the proof document, outline and HTML presentation. All 57
theories passed the mandatory AFP lint checks with no warnings.

## Build

Use **Isabelle2026** with the matching AFP release
(providing the required AFP sessions `Polynomials` and
`Polynomial_Interpolation`). From this entry directory, with `isabelle` on
`PATH` and `AFP` pointing to the AFP `thys` directory (or registered as an
Isabelle component), check the theories with:

```sh
isabelle build -d "$AFP" -D . Dixmier_Mass_Six
```

Build the proof PDF, outline PDF, and browser information with:

```sh
isabelle build -v -o browser_info -o "document=pdf" \
  -o "document_variants=document:outline=/proof,/ML" -d "$AFP" -D .
```

Document generation uses Isabelle's standard built-in LaTeX document builder
(LuaLaTeX and BibTeX). The document contains the introduction, bibliography,
and Isabelle-generated theory text. The outline variant hides proof and ML
bodies while retaining theorem statements.

## Paper and related formalization

The proof follows Idris Ali Shaik's
[The rank-one Dixmier conjecture for elements of mass at most six](https://zenodo.org/records/23161793),
version 1.10.6, Theorem 1.1, and its
[registered Lean formalization](https://palomar-registry.org/entry?id=PALOMAR-2026-10-05-000006&version=2),
Palomar version 2, [Lean source at the registered commit](https://github.com/shaikidris/DixmierMassSix-Palomar/tree/61783d52b6ae44cd2d8d20ad6cb798e7bbbce3ff).
The literature sources include Guccione, Guccione and Valqui's
[shape of counterexamples](https://arxiv.org/abs/1111.6100v3) and
[homogeneous-component argument](https://arxiv.org/abs/2402.11135v1),
and [Han and Tan's Newton and one-sided-grade arguments](https://arxiv.org/abs/2210.00257v1).

## Authorship and license

The mathematical conception, manuscript, verification of the mathematical results, and part of the Lean 4 formalization were carried out by the author, with AI assistance as disclosed in the respective manuscript or code. OpenAI Codex generated a substantial portion of the Isabelle/HOL formalization while porting the existing Lean 4 development, including proof reconstruction, supporting lemmas, proof-script adaptation, and build troubleshooting. Google Gemini via Antigravity also assisted with theory consolidation, migration to Isabelle2026 and build verification. The resulting formal proofs were checked by Isabelle’s kernel.

The Isabelle entry uses the [BSD 3-Clause license](LICENSE).
[COPYING.source](COPYING.source) preserves the MIT copyright and permission notice
from the pinned registered Lean source. Maintainer: Idris Ali Shaik.
