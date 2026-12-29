# Partial Lean formalization for comparison DAGs

Start with [Dag.Scale.joint_count](Dag/TheoremFive.lean). It proves the joint
count in **Theorem 6** of the [combined preprint](../../online-multiselection.pdf)
and its linear corollary. The complete word RAM algorithm in Theorem 1 remains
outside the verified scope.

## From the paper to the code

Lean uses zero-based positions. For a nonempty finite vertex set, a compatible
order and a valid composition of its size, [Radii](Dag/Construct.lean)
constrains the distance and number of nearby successors for each marked
position. In particular, the left constraint tests all predecessors and allows
distance $i+1$ at position $i$ when there is no predecessor. The right
constraint counts only strict successors before $i+d_i$.

With $L=\log_2 M$ and $S$ the sum of the [charges](Dag/Joint.lean) over
the marked positions, the conclusion is

$$
S\le L+2n\log_2(1+L/n)+37n
\qquad\text{and}\qquad S\le 4L+37n.
$$

This proof derives the counting bound from the order and radius hypotheses.
It uses an exchange argument developed for the formalization. The asymptotic
sharpness discussion after Theorem 6 is separate.

The Lean sources originated with a standalone DAG manuscript. Some comments
and module names retain its numbering. Use the following map when reading the
combined paper.

| Combined preprint | DAG manuscript | Entry points and scope |
| --- | --- | --- |
| Problem and Theorem 1 | Problem and Theorem 1 | [Online](Dag/Online.lean) specifies exact answers to adaptive requests. [Buffer](Dag/Buffer.lean) proves the buffering step. [Simultaneous](Dag/Simultaneous.lean) proves conditional probability and expectation statements given local hypotheses. |
| Theorem 6 | Theorem 5 | [TheoremFive](Dag/TheoremFive.lean) proves both inequalities above. |
| Proposition 8 | Proposition 7 | [Clock](Dag/Clock.lean) proves the cutoff and chain bounds. [GroupTree](Dag/GroupTree.lean) combines charges given structural certificates. |
| Theorem 10 and Appendix A | Theorem 9 and Appendix A | [Raw](Dag/Raw.lean) proves coverage for the constructed lists. [Parameters](Dag/Parameters.lean) proves a joint bound on four budgets in a finite resampling model. |
| Heap selection interface | Appendix B, Lemma 13 | [HeapSelect](Dag/HeapSelect.lean) verifies exact selection for an abstract driver and conditional operation counts. |

The project does not derive all local hypotheses from an implementation.
Open steps include the random-bit construction, hashing, timeout analysis,
the implementation of the heap interface and end-to-end time and space
accounting. The forest proofs have a [separate archive](../forest-multiselection-lean.zip).
Neither formalization verifies the benchmark implementations.

## Run the checks

Install Git, Bash and Lean with Lake. The [toolchain](lean-toolchain) and
[manifest](lake-manifest.json) pin Lean and mathlib to 4.24.0. A first build
needs network access and several GB of disk space for dependencies.

```bash
cd companion/dag
bash verify.sh
```

The [script](verify.sh) builds [Dag.Stage3](Dag/Stage3.lean), which imports
the full development including the modules beyond [Dag.lean](Dag.lean).
[Audit.lean](Audit.lean) checks coverage and follows axiom dependencies,
allowing only `propext`, `Classical.choice` and `Quot.sound`.
[Replay.lean](Replay.lean) replays project declarations in dependency order
against an environment containing the external imports.

A clean project build using cached dependencies checked 74 modules and
replayed 2,500 distinct safe declarations, including 1,467 distinct theorem
declarations. The replay separately reports three identical theorem copies
and 31 recursive auxiliaries. These counts include internal lemmas.
OpenAI Codex developed the Lean code. The correspondence between the
formal statements and the paper still requires independent human review.
