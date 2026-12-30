# A complete metric space with a continuous weak selection that is not weakly orderable

For a Hausdorff space X let F₂(X) be the family of its subsets with one or two points and [X]³ the family
of its subsets with exactly three points, with the Vietoris topology. A *continuous selection* for such a
family 𝒟 is a continuous map f : 𝒟 → X with f(S) ∈ S for every S ∈ 𝒟. A *continuous weak selection* for X
is a continuous selection for F₂(X). The space X is *weakly orderable* if there is a linear order on X
whose order topology is contained in the topology of X; then S ↦ min S is a continuous selection for all
these families.

**Theorem.** There is a complete metric space X with a continuous weak selection such that [X]³ has no
continuous selection. So X is not weakly orderable.

This answers Question 48 of V. Gutev's survey *Extension of hyperspace selections* (arXiv:2310.19085v2,
Section 6) for metrizable spaces:

> Let X be a (zero-dimensional) metrizable space with a continuous weak selection. Then, is it true that
[X]³ also has a continuous selection?

The answer is no. We found no earlier answer. The space contains arcs. So the question for
*zero-dimensional* metrizable spaces is **not** answered here. It is answered, also
in the negative, in
[zero-dimensional-not-weakly-orderable](https://github.com/m5991/zero-dimensional-not-weakly-orderable).

It is also an example for the weak orderability problem of J. van Mill and E. Wattel (1981): is every
space with a continuous weak selection weakly orderable? The answer "no" is due to M. Hrušák and I.
Martínez-Ruiz (2009). For separable metrizable spaces the answer is "yes" (V. Gutev 2007). We found no
earlier example that is metrizable.

* [PROOF.md](PROOF.md): the complete proof, about three pages.
* [NotOrderable.lean](NotOrderable.lean): the same proof in Lean 4 with Mathlib. The theorem is
  `exists_complete_space`; the consequences are `question_48_metrizable` and
  `weak_orderability_metrizable`.

## The space in a few words

Over each real number x there are three vertices (x, 0), (x, 1), (x, 2). For real numbers x < y there are
three arcs, from (x, j) to (y, j + 1), where j + 1 is taken modulo 3. An arc does not reach its ends: at
both ends there is a gap of length y − x. So only short arcs come close to a vertex. The three arcs over
(x, y) are connected. So a continuous selection for [X]³ would choose the same arc all along, and the
number of the chosen vertex would have to grow by one from x to y whenever y − x is small enough. This is
impossible, because ℝ is uncountable. A weak selection exists because "j is preferred to j + 1" is a good
rule for two of the three numbers (rock, paper, scissors), and because intervals can be compared by their
position and length.

## What is proved, assumed and unchecked

| | |
|---|---|
| Proved | The theorem and the two consequences. All of it is formalised, without `sorry` and without `native_decide`. |
| Assumed | Only the three standard axioms of Lean: `propext`, `Classical.choice`, `Quot.sound`. |
| Checked by program | Lean 4.36.0; Lean's kernel again on the compiled file (`leanchecker-paranoid`); [nanoda](https://github.com/ammkrn/nanoda_lib), an independent kernel written in Rust. |
| Not formalised | The remarks in Section 5 of PROOF.md. |
| Not checked | No mathematician has reviewed the text yet. That we found no earlier answer does not prove that there is none. We could not read two papers on the subject, see below. |

## How to check it

With [elan](https://github.com/leanprover/elan) and git installed:

```
./check/run.sh                  # downloads the compiled Mathlib (about 7 GB), then runs all three checks
python3 check/definitions.py    # compares the copied definitions with those of Formal Conjectures
```

The checks take a few minutes after the download. [check/results.txt](check/results.txt) is the output of
our run. The definitions of a selection and of F_n(X) are copied unchanged from [Formal
Conjectures](https://github.com/google-deepmind/formal-conjectures) (`Chapter17.lean`). The definitions of
[X]ⁿ (`exactFamily`) and of a weakly orderable space (`WeaklyOrderable`) are ours; they stand at the top
of the Lean file. In Lean a selection is a map on all subsets of X that is continuous on the family.

## What is not ours

**The questions** are from Gutev's survey and from the paper of van Mill and Wattel.

**Earlier examples.** M. Hrušák and I. Martínez-Ruiz (2009) gave a space with a continuous weak
selection that is not weakly orderable; it is separable and locally compact. In December 2026 the project
[topology-by-example](https://github.com/DRMacIver/topology-by-example) recorded further examples, among
them a normal space (TBE-OP-1327, by Codex under the direction of David R. MacIver) and a space with a
Lindelöf square (TBE-OP-3436, by the same). None of them is metrizable.

**The idea of the covering.** The space of TBE-OP-0708 and TBE-OP-1765 in the same project (27 December
2026, by Claude Code under the direction of Deklan Webster) is a twisted covering with three sheets; it
has a continuous weak selection, and [X]³ has no continuous selection. That space is not metrizable. Our
space is also a covering with three sheets. An earlier space of ours, in
[selections-every-prime](https://github.com/m5991/selections-every-prime), has isolated points where the
present space has arcs; it is not metrizable either.

**What we add:** a metrizable space, even a complete metric one.

## Sources, and how we know them

"Read" means that the passages named here were read in the source itself.

| Source | Used for | How |
|---|---|---|
| V. Gutev, *Extension of hyperspace selections*, arXiv:2310.19085v2 (2024); Questions Answers Gen. Topology 43 (2025) | Question 48 and what was known | the arXiv version read, the journal version not |
| V. Gutev, *Weak orderability of second countable spaces*, Fund. Math. 196 (2007) | separable metrizable spaces | the statements of the theorems read |
| M. Hrušák and I. Martínez-Ruiz, *Selections and weak orderability*, Fund. Math. 203 (2009) | the counterexample of 2009 | abstract and questions read |
| J. van Mill and E. Wattel, *Selections and orderability*, Proc. Amer. Math. Soc. 83 (1981) | the weak orderability problem | quoted from the survey |
| topology-by-example, TBE-OP-0708, 1327, 1765, 3436 (December 2026) | the examples named above | the records read, the Lean files in part, nothing compiled |
| V. Gutev and T. Nogura, *Weak orderability of topological spaces*, Topology Appl. 157 (2010); V. Gutev, *Selection topologies*, Topology Appl. 196 (2015) | — | **not read** (no access); they could contain remarks on the metrizable case |

## How this was made

AI agents (Claude, by Anthropic) found the space and this proof, wrote the Lean file and wrote this text,
on 30 December 2026. Other AI agents that saw nothing but the statement and the proof searched it for an
error; they found it correct and asked for some clearer sentences, which are now in the text. No human
mathematician has taken part yet. Corrections and references to earlier work are welcome.

## Licence

Apache License 2.0, see [LICENSE](LICENSE) and [NOTICE](NOTICE).
