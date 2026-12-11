# $E_6$, $E_7$, their duals and $Λ_{23}$ are locally optimal lattice quantizers

[![Checks](https://github.com/6/clank-lab/actions/workflows/locally-optimal-lattice-quantizers.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/locally-optimal-lattice-quantizers.yml)

A [lattice](https://en.wikipedia.org/wiki/Lattice_(group)) is a regular grid of points in space. Rounding every point of space to the nearest grid point, as in [vector quantization](https://en.wikipedia.org/wiki/Vector_quantization), makes an error, and the normalized second moment measures its average size at a fixed density of grid points, whatever the grid's orientation and scale. In 1996 and 1998 Erik Agrell and Thomas Eriksson searched numerically for the lattices with the smallest normalized second moment and found local minima at the lattices of the [root systems](https://en.wikipedia.org/wiki/Root_system) E6 and E7, at their duals E6\* and E7\*, and at the [E8 lattice](https://en.wikipedia.org/wiki/E8_lattice). On December 7, 2026, Michael Deeb posted a general test for a lattice to be a strict local minimum, which combines the lattice's symmetry with an upper bound for its normalized second moment, and proved with it that E8, the Barnes–Wall lattice BW16 and the [Leech lattice](https://en.wikipedia.org/wiki/Leech_lattice) are strict local minima. We prove a case of the same test with explicit constants, check the proof in Lean, and apply it to E6, E6\*, E7, E7\* and the 23-dimensional laminated lattice Λ23: every small change of shape that is not a rotation or a change of scale makes their normalized second moment larger. For E6, E6\*, E7 and E7\*, Deeb's test with their published normalized second moments also gives this. It does not decide whether these lattices are globally optimal.

Written proof, with Lean and computer checks; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.24989653](https://doi.org/10.5281/zenodo.24989653)

## Abstract

The normalized second moment $G(L)$ of a lattice $L\subset\mathbb{R}^n$ is the mean squared distance from a random point to $L$, scaled to be invariant under rotations and dilations; lattices with small $G$ are good quantizers. We prove that $E_6$, $`E_6^*`$, $E_7$, $`E_7^*`$ and the laminated lattice $\Lambda_{23}$ are strict local minima of $G$ among lattices; Agrell and Eriksson had found the first four numerically. Deeb proved that $L$ is a strict local minimum if its automorphism group acts irreducibly on the traceless symmetric matrices and $G(L)<n\lambda/(2(n+1)(n+2)\mathrm{vol}(L)^{2/n})$, where $\lambda$ is the minimal squared length of a nonzero vector of $L$ and $\mathrm{vol}(L)$ its covolume, and deduced this for $E_8$, the Barnes–Wall lattice $BW_{16}$ and the Leech lattice; with published values of $G$, the criterion also gives $E_6$, $`E_6^*`$, $E_7$ and $`E_7^*`$. We prove the criterion when the action is absolutely irreducible, by a lower bound, with explicit constants, for the second moment of the Voronoi cell of a deformed lattice in terms of integrals over the facets of the original cell, and we obtain all five lattices from symmetry certificates and upper bounds for $G$ that use no published value of $G$. The criterion, the lower bound and the step from the certificates to the criterion's hypotheses are proved in Lean from the definitions; the bounds for $G$ rest on a proposition proved in the paper.

This work has not yet been reviewed by experts. The proofs, computations, code and text, including the Lean formalization, were produced by AI models from OpenAI and Anthropic, working under the author's direction.

## Check it

Theorems 1 and 3 of the paper, and the step from a certificate (a Gram matrix, integer symmetries with a commutant bound modulo a prime, a lower bound for the minimal norm and an upper bound for the normalized second moment) to the hypotheses of Theorem 1, are proved in Lean 4 with Mathlib. The [Lean documentation](lean/README.md) explains how the formal statements match the paper. With [elan](https://github.com/leanprover/elan) installed, from this folder:

```sh
cd lean
lake exe cache get
lake build
```

The build checks the proofs and that they use only Lean's three standard axioms. With the Mathlib cache it takes three to seven minutes of processor time and about 7.5 GB of memory.

Two programs, run from one script, check the facts about the ten lattices that the Lean theorem takes as hypotheses: the symmetries and their commutant, the minimal norm, and a certified upper bound for the normalized second moment. The script needs Python 3.10 or later and a C compiler. From this folder:

```sh
python3 -m pip install -r checks/requirements.txt
sh checks/run.sh
```

It takes five to eleven minutes of processor time and prints 29 lines starting `ok:`. The [checker documentation](checks/README.md) describes each step.

## Credits

Erik Agrell and Thomas Eriksson's numerical optimization found E6\*, E7\* and E8 as the principal and E6 and E7 as secondary local minima in dimensions six to eight; Agrell, Daniel Pook-Kolb and Bruce Allen describe the conjecture that E8 is the unique local optimum in dimension eight. Michael Deeb posted the criterion, in a more general form, with proofs that E8, BW16 and the Leech lattice are strict local minima, on December 7, 2026; this work began after that posting without knowledge of it, and the paper cites each of Deeb's results. Agrell and Allen proved that every locally optimal lattice has white quantization error and that this first-order condition is not sufficient. Earlier local minima, in dimensions three and four, are due to Barnes and Sloane, Velásquez Soto, Zimmermann and Tianle Liu. The use of symmetry follows Sarnak and Strömbergsson. [Deeb's papers](https://github.com/mikewolfd/fast-silicon/tree/main/research) · [Agrell and Allen, Theorem 2](https://arxiv.org/abs/2202.09605v2) · [Agrell, Pook-Kolb and Allen](https://arxiv.org/abs/2401.01799)

The proof decomposes the Voronoi cell into pyramids as Conway and Sloane did, and is formalized in Lean 4 with Mathlib. The certificates use the Dawson–Sankoff inequality, Fincke–Pohst enumeration, Gram matrices from Gabriele Nebe and Neil Sloane's catalog of lattices, and Arb ball arithmetic through python-flint. [Further credits](checks/README.md#further-credits)

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamLocallyOptimalLatticeQuantizers2026,
  author       = {Graham, Peter},
  title        = {{E6, E7, their duals and Λ23 are locally optimal lattice quantizers}},
  year         = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/locally-optimal-lattice-quantizers-v1/results/locally-optimal-lattice-quantizers}},
  doi          = {10.5281/zenodo.24989653}
}
```
