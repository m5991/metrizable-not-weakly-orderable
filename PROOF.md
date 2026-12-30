# A complete metric space with a continuous weak selection that is not weakly orderable

## 1. Statement

All spaces are Hausdorff. For a space X let [X]ⁿ be the family of all subsets of X with exactly n points
and F_n(X) the family of all nonempty subsets with at most n points, both with the Vietoris topology. A
*continuous selection* for a family 𝒟 of nonempty subsets of X is a continuous map f : 𝒟 → X with f(S) ∈ S
for every S ∈ 𝒟. A *continuous weak selection* for X is a continuous selection for F_2(X). The space X is
*weakly orderable* if there is a linear order on X whose order topology is contained in the topology of X.

If X is weakly orderable, then S ↦ min S is a continuous selection for F_n(X) and for [X]ⁿ, for every n ≥
1; this is well known. (Separate the points of S by disjoint open sets that are convex in the order.) In
particular, X has a continuous weak selection. Whether the converse holds was asked by J. van Mill and E.
Wattel (1981). M. Hrušák and I. Martínez-Ruiz (2009) found a counterexample, which is separable and
locally compact.

**Theorem.** There is a complete metric space X such that

(a) X has a continuous weak selection;

(b) [X]³ has no continuous selection.

So X is not weakly orderable, and F_n(X) has no continuous selection for n ≥ 3.

*The question.* Question 48 of V. Gutev's survey *Extension of hyperspace selections* (arXiv:2310.19085v2)
reads: "Let X be a (zero-dimensional) metrizable space with a continuous weak selection. Then, is it true
that [X]³ also has a continuous selection?" By the theorem the answer is negative for metrizable spaces.
The space X below contains arcs, so the theorem says nothing about zero-dimensional metrizable spaces. For
them the question remains open here; it concerns only the spaces that are not strongly zero-dimensional,
see below.

*What was known.* Every separable metrizable space with a continuous weak selection is weakly orderable
(Gutev 2007), and so is every strongly zero-dimensional metrizable space; both are quoted from the survey.
In particular, the space of Hrušák and Martínez-Ruiz is not metrizable. In December 2026 the public
project topology-by-example (https://github.com/DRMacIver/topology-by-example, folder
data/open-problems/solutions, read on 30 December 2026) recorded several spaces with a continuous weak
selection that are not weakly orderable, among them a normal space (TBE-OP-1327) and a space with a
Lindelöf square (TBE-OP-3436), and a space for which [X]³ has no continuous selection (TBE-OP-0708,
TBE-OP-1765). The last one is, as ours, a covering with three sheets. None of these spaces is metrizable.
The idea of a covering with three sheets, on which a rule of the kind "rock, paper, scissors" gives a weak
selection, is therefore not new; new, as far as we know, is a metrizable space.

## 2. The space

Let ℤ/3 = {0, 1, 2} be the group with three elements. The set X consists of

* the *vertices* (x, j) with x ∈ ℝ and j ∈ ℤ/3, and
* the *arcs* A(x, y, j) = {(x, y, j, t) : 0 ≤ t ≤ 1}, for all real numbers x < y and all j ∈ ℤ/3.

The arc A(x, y, j) leads from the vertex (x, j) to the vertex (y, j + 1). These two vertices are the
*ends* of its points. They do not belong to the arc; there is a gap of length y − x between the arc and
each of its ends. For a point p = (x, y, j, t) we put

δ(p, (x, j)) = t + (y − x) and δ(p, (y, j + 1)) = (1 − t) + (y − x).

A vertex v is the only end of itself, and δ(v, v) = 0. Two points that do not lie on the same arc have at
most one common end, because the two ends (x, j) and (y, j + 1) of an arc, with x < y, determine x, y and
j. The distance d(p, q) is defined as follows.

* If p = (x, y, j, t) and q = (x, y, j, t′) lie on the same arc, then d(p, q) = |t − t′|.
* If they do not lie on the same arc and have a common end v, then d(p, q) = min{1, δ(p, v) + δ(q, v)}.
* Otherwise d(p, q) = 1.

If v ≠ w are the two ends of a point p of an arc, then

(1) δ(p, v) + δ(p, w) ≥ 1.

**Lemma 1.** d is a complete metric on X.

*Proof.* Clearly d is symmetric, and d(p, q) = 0 only for p = q, because δ(p, v) = 0 only for p = v. We
have d ≤ 1. If v is a common end of p and q, then d(p, q) ≤ δ(p, v) + δ(q, v); this is also true for two
points of the same arc, and it will be used for them too. If p and q lie on the same arc with the end v,
then |δ(p, v) − δ(q, v)| = d(p, q).

*Triangle inequality* d(p, s) ≤ d(p, q) + d(q, s). We may assume that both numbers on the right are less
than 1. If the three points lie on one arc, the inequality is clear. If p and q lie on one arc and s does
not, then q and s have a common end v with d(q, s) = δ(q, v) + δ(s, v), and d(p, s) ≤ δ(p, v) + δ(s, v) ≤
d(p, q) + d(q, s). The case that q and s lie on one arc and p does not is the same. In the remaining case
p and q have a common end v, and q and s have a common end w, with d(p, q) = δ(p, v) + δ(q, v) and d(q, s)
= δ(q, w) + δ(s, w). If v = w, then d(p, s) ≤ δ(p, v) + δ(s, v) ≤ d(p, q) + d(q, s). If v ≠ w, then d(p,
q) + d(q, s) ≥ δ(q, v) + δ(q, w) ≥ 1 by (1).

*Completeness.* Let (p_n) be a Cauchy sequence. It is enough to find a convergent subsequence. If
infinitely many p_n lie on one arc, then a subsequence converges, because the arc is isometric to [0, 1].
If infinitely many p_n are equal, the same is true. Otherwise there is a subsequence such that no two of
its members are equal or lie on the same arc; we may assume that this is the sequence itself. Let 0 < ε ≤
1/2, and let N be so large that d(p_m, p_n) < ε for all m, n ≥ N. Then for all m ≠ n with m, n ≥ N the
points p_m and p_n have a common end v with δ(p_m, v) + δ(p_n, v) < ε ≤ 1/2. By (1) the point p_m has at
most one end v with δ(p_m, v) < 1/2. So v does not depend on n, and by symmetry not on m, nor on ε. Hence
d(p_m, v) ≤ δ(p_m, v) < ε for all m ≥ N, and p_m → v. ∎

Let B(p, ε) be the open ball. The definition of d gives:

(2) If v is a vertex and 0 < ε ≤ 1, then B(v, ε) consists of v and of all points p of arcs that have the
end v and satisfy δ(p, v) < ε. The arcs A(x, y, j) that contain such points satisfy y − x < ε.

(3) If p ∈ A(x, y, j) and 0 < ε ≤ min{1, y − x}, then B(p, ε) ⊂ A(x, y, j). In particular, every arc is an
open subset of X.

## 3. The three-point sets have no continuous selection

Suppose that f is a continuous selection for [X]³. For x ∈ ℝ let V(x) = {(x, 0), (x, 1), (x, 2)}, and let
s(x) ∈ ℤ/3 be such that f(V(x)) = (x, s(x)). The balls of radius 1 around the points of V(x) are pairwise
disjoint by (2), since an arc has at most one end (x, j) for given x. The sets S ∈ [X]³ that have a point
in B((x, j), ε) for each j ∈ ℤ/3 form a neighbourhood of V(x) in [X]³ if 0 < ε ≤ 1, and these
neighbourhoods are a base at V(x); such a set S has exactly one point in each of the three balls. As f is
continuous at V(x), there is a number ε(x) with 0 < ε(x) < 1 such that the following holds: if S ∈ [X]³
has a point in B((x, j), ε(x)) for each j ∈ ℤ/3, then f(S) ∈ B((x, s(x)), 1), so that f(S) is the point of
S in B((x, s(x)), ε(x)).

Let x < y. For t ∈ [0, 1] let T(t) = {(x, y, j, t) : j ∈ ℤ/3} ∈ [X]³. The map T : [0, 1] → [X]³ is
continuous, and so is t ↦ f(T(t)). Since [0, 1] is connected and the arcs are open, f(T(t)) lies on the
same arc A(x, y, c) for all t.

* The point (x, y, j, 0) has the distance at most y − x from (x, j). So if y − x < ε(x), then f(T(0)) =
  (x, y, s(x), 0) and c = s(x).
* The point (x, y, j, 1) has the distance at most y − x from (y, j + 1). So if y − x < ε(y), then f(T(1))
  = (x, y, s(y) − 1, 1) and c = s(y) − 1.

This shows:

(4) If x < y and y − x < min{ε(x), ε(y)}, then s(y) = s(x) + 1.

The set ℝ is the union of the countably many sets R(i, n) = {x : s(x) = i, ε(x) > 1/n} with i ∈ ℤ/3 and n
≥ 1. So one of them is uncountable. It contains two numbers x < y with y − x < 1/n. Then s(y) = s(x), in
contradiction to (4). This proves (b). If F_n(X) had a continuous selection for some n ≥ 3, one could
restrict it to [X]³. So F_n(X) has none, and X is not weakly orderable. ∎

## 4. A continuous weak selection

To every point p we assign a closed interval I(p) ⊂ ℝ: I(p) = [x, x] for p = (x, j), and I(p) = [x, y] for
p ∈ A(x, y, j). Let |I(p)| be its length. At each end point of I(p) the point p has a *label* in ℤ/3: the
vertex (x, j) has the label ℓ_p(x) = j, and a point p ∈ A(x, y, j) has the labels ℓ_p(x) = j and ℓ_p(y) =
j + 1. So the ends of p are the vertices (u, ℓ_p(u)), where u runs through the end points of I(p).

(5) If u and u′ are common end points of I(p) and I(q), then ℓ_q(u) − ℓ_p(u) = ℓ_q(u′) − ℓ_p(u′).

For u ≠ u′ the points p and q lie on arcs A(x, y, j) and A(x, y, i) over the same interval, and both
differences are i − j.

For any two different points p, q ∈ X we choose one of them.

* **Rule 1.** If I(p) and I(q) have a common end point u with ℓ_p(u) ≠ ℓ_q(u): choose p if ℓ_q(u) = ℓ_p(u)
  + 1, and q if ℓ_p(u) = ℓ_q(u) + 1.
* **Rule 2.** If Rule 1 does not apply, and p and q lie on the same arc: choose the point with the smaller
  parameter t.
* **Rule 3.** If Rules 1 and 2 do not apply, and I(p) and I(q) are disjoint: choose the point whose
  interval lies to the left of the other one.
* **Rule 4.** In all other cases choose the point with the shorter interval; if both have the same length,
  choose the one whose interval begins further to the left.

In Rule 1 exactly one of the two cases occurs, because 1 ≠ −1 in ℤ/3, and by (5) the choice does not
depend on u. In Rule 4 the intervals I(p) and I(q) are different: if they were equal and Rule 1 did not
apply, then p and q would have the same labels, and they would be equal or lie on the same arc. So the
choice is well defined.

**Lemma 2.** Let p be chosen from {p, q}. If p′ is close enough to p and q′ is close enough to q, then p′
is chosen from {p′, q′}.

*Proof.* Let p and q be any two different points; it does not matter here which of them is chosen. We show
that the choices from {p, q} and from {p′, q′} are made in the same way if d(p′, p) < ε and d(q′, q) < ε,
for a suitable ε ≤ 1. Rule 2 will play a part only in the last case: in the other cases Rule 1 applies, or
the intervals I(p′) and I(q′) are different.

*Two vertices p = (u, i), q = (w, k) with u ≠ w.* Let ε ≤ |u − w|/2. By (2), u ∈ I(p′), |I(p′)| < ε, w ∈
I(q′) and |I(q′)| < ε. So I(p′) and I(q′) are disjoint and lie in the same order as u and w. Rule 3
applies to both pairs.

*Two vertices p = (u, i), q = (u, k) with i ≠ k.* Let ε = 1. By (2), u is an end point of I(p′) with the
label i, and an end point of I(q′) with the label k. So Rule 1 applies to both pairs, with the same
labels.

*A vertex p = (u, i) and a point q of an arc.* Let J = I(q) = [c, d], and let ε ≤ min{1, d − c}. Then q′
lies on the same arc as q by (3), so it has the same interval J and the same labels. By (2), u is an end
point of I(p′) with the label i, and |I(p′)| < ε ≤ d − c.

* If u ∉ J, let also ε ≤ |u − c| and ε ≤ |u − d|. Then I(p′) is disjoint from J and lies on the same side
  of J as u. Rule 3 applies to both pairs.
* If c < u < d, let also ε ≤ u − c and ε ≤ d − u. Then I(p′) ⊂ (c, d). So I(p′) and J have no common end
  point and are not disjoint. By Rule 4 the shorter interval decides: p is chosen from {p, q}, and p′ from
  {p′, q′}.
* If u is an end point of J and ℓ_q(u) ≠ i, then Rule 1 applies to both pairs, with the same labels at u.
* If u is an end point of J and ℓ_q(u) = i, then u is the only common end point of I(p′) and J, because
  |I(p′)| < d − c. So Rule 1 does not apply to {p′, q′}, nor to {p, q}. The intervals are not disjoint. So
  by Rule 4 the shorter interval decides: p is chosen from {p, q}, and p′ from {p′, q′}.

*Two points p, q of arcs.* By (3) we may assume that p′ lies on the same arc as p, and q′ on the same arc
as q. If the two arcs are different, then the choice depends only on the arcs. If p and q lie on the same
arc and have the parameters t_p ≠ t_q, let also ε ≤ |t_p − t_q|/2; then Rule 2 applies to both pairs, with
the same order of the parameters. ∎

Now let f({p}) = p, and for p ≠ q let f({p, q}) be the chosen point. This map f : F_2(X) → X is
continuous. At {p, q} with p ≠ q this follows from Lemma 2: let p be chosen, let U be a neighbourhood of
p, and let U_p ⊂ U and U_q be disjoint neighbourhoods of p and q as in Lemma 2. If S ∈ F_2(X) is contained
in U_p ∪ U_q and meets U_p and U_q, then S = {p′, q′} with p′ ∈ U_p and q′ ∈ U_q, and f(S) = p′ ∈ U. At
{p}: if U is a neighbourhood of p and S ⊂ U, then f(S) ∈ S ⊂ U. This proves (a). ∎

## 5. Remarks

These remarks are not used above and are not part of the Lean proof (the file NotOrderable.lean).

1. *Weight.* The construction works with any uncountable set of real numbers in place of ℝ. With a set of
cardinality ω₁ one obtains a space of weight ω₁. This is the least possible weight, because a metrizable
space of countable weight with a continuous weak selection is weakly orderable (Gutev 2007).

2. *Local properties.* X is not locally separable at the vertices, and it is locally an interval at all
other points. A locally separable metrizable space with a continuous weak selection is weakly orderable:
it is the topological sum of separable metrizable spaces, each of them is weakly orderable by Gutev's
theorem, and one can put these orders one after the other.

3. *Coverings.* The map that forgets the label j is a covering with three sheets of a metric graph with
gaps, and the argument of Section 3 shows that this covering has no continuous section.

4. *Other numbers.* If ℤ/3 is replaced by ℤ/n for an odd number n ≥ 3, and Rule 1 by "choose p if ℓ_q(u) −
ℓ_p(u) ∈ {1, …, (n − 1)/2}, and q otherwise", then the same proof gives a complete metric space with a
continuous weak selection for which [X]ⁿ has no continuous selection.
