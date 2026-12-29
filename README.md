# Changing probabilistic serial at a single first-choice profile

[Zenodo DOI](https://doi.org/10.5281/zenodo.25747105)

**Independent preprint · 2026-12-29** · [Yuanhongde Wang](https://orcid.org/0009-0002-0915-1481) · [Paper (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex)

Another proof of a known negative answer to [Alcalde and Peris, JET 218 (2024), 105845, abstract p. 1](https://doi.org/10.1016/j.jet.2024.105845). [Saban and Sethuraman, Algorithm 1 and Theorem 2](https://www.columbia.edu/~js1353/pubs/ds-lex.pdf#page=9) already establish nonuniqueness. For every n ≥ 3 on the full strict unit assignment domain there are independent changes at labelled first-choice vectors with one duplicate, preserving support for weights below one, lexicographic efficiency, envy-freeness and strategy-proofness. A separate argument classifies all three-agent rules without symmetry assumptions. Not a refutation of the SD-envy characterization; no priority claim.

[Alcalde 与 Peris，JET 218 (2024)，105845，第 1 页摘要](https://doi.org/10.1016/j.jet.2024.105845) 所问唯一性已有 [Saban 与 Sethuraman 算法 1、定理 2](https://www.columbia.edu/~js1353/pubs/ds-lex.pdf#page=9) 的否定答案。本稿是已知结论的另一证明：任意 n≥3、单位供需、完整严格排序域，分别在仅一项首选重复的向量上调整分配；权重小于一时不改支持，保持字典序效率、无嫉妒和如实报告的激励相容性。另独立刻画三人情形的所有规则，不假定匿名性或中立性。不反驳随机占优无嫉妒的刻画，不主张首解。

## Verification

Lean 4.36.0, pinned Mathlib, one portable module and eight standard-axiom checks. Real-matrix support transfer and a conditional gluing theorem for all three axioms are verified. PS inputs, collision timing and bounds, parameter recovery and the three-agent classification are paper proofs.

[Lean source](Key.lean) · [Reproduction log](VERIFICATION.txt). The manuscript is not an end-to-end Lean proof. This AI-assisted preprint has not been peer reviewed. The venues cited below are sources of the questions, not publication venues for this work. No priority claim is made.

## Problem sources and related work

- [Alcalde and Peris · Journal of Economic Theory 218 (2024), 105845, abstract p. 1](https://doi.org/10.1016/j.jet.2024.105845)
- [Question · authors' abstract](https://personal.ua.es/jose.alcalde/cor.html)
- [Saban and Sethuraman · Journal of Mathematical Economics 50 (2014), 283–289](https://doi.org/10.1016/j.jmateco.2013.12.002)
- [Earlier proof · Hybrid, Algorithm 1 and Theorem 2](https://www.columbia.edu/~js1353/pubs/ds-lex.pdf#page=9)
- [Bogomolnaia · Theorem 2 and Remark 6](https://doi.org/10.1016/j.jet.2015.04.008)
- [Schulman and Vazirani · Theorems 1 and 2](https://doi.org/10.4230/LIPIcs.FSTTCS.2015.543)

## Reproduce

Use the pinned Lean toolchain via elan, Python 3.10+ for any finite tests, and Tectonic for the PDF.

```sh
lake update
lake exe cache get
sh verify.sh
tectonic --untrusted paper/main.tex
```

## Citation and rights

See [citation metadata](CITATION.cff) and the [license](LICENSE). Copyright © 2026 Yuanhongde Wang. All rights reserved.
