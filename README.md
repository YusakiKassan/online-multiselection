# Online Multiselection under Partial Information

> OpenAI Codex contributed substantially to the problem formulation, algorithm design, proofs, and writing. Independent human verification is pending. See the AI methodology statement on page 47.

**[Read the preprint (PDF, 48 pages)](online-multiselection.pdf)** · [TeX](online-multiselection.tex) · [Source archive](online-multiselection-source.zip) · [Lean proofs for forests](companion/forest-multiselection-lean.zip)

Suppose a directed acyclic graph records some known comparisons among distinct keys.
Each request asks for the labels of the smallest $b$ remaining keys, in any order.
The next request arrives only after the current batch has been returned.
How much work can we save by using the known comparisons and leaving each batch unordered?

## What counts as a different answer?

Fix the batch sizes that were actually requested. Cut each compatible total order
into batches of those sizes and forget the order **within** each batch.
Let $M$ count the distinct sequences of sets that remain.

For example, suppose every key in one group of $k$ keys is smaller than every
key in a second group of the same size. Nothing else is known. There are
$(k!)^2$ possible orders. Two requests of size $k$ have just one possible
answer sequence. With singleton requests, every order gives a different sequence.

## Results

The paper measures total time through exhaustion on a comparison word RAM,
including preprocessing and writing all labels. Here $n$ counts keys and $m$ counts
input edge records. Neither algorithm needs to compute $M$.

| Known comparisons | Total time | Working space |
| --- | --- | --- |
| Arbitrary DAG, Theorem 1 | $O(n+m+\log M)$ with high probability | $O(n+m)$ words |
| Rooted forest, Theorem 2 | $\Theta(n+\log M)$ deterministic worst case | $O(n)$ words |

The randomized algorithm always terminates and answers correctly. For each graph
and compatible key order fixed before sampling, the time bound holds with
probability at least $1-O(n^{-3})$ simultaneously for all exhausting request
sequences, including adaptive ones. The bound is asymptotic. The construction
falls back to sorting for $n < 2^{2^{27}}$ (pp. 2 and 25).

The forest bound is optimal in the worst case over compatible orders for each
fixed forest and sequence of batch sizes. Each tree may orient its edges
uniformly toward or away from its root.

## Reading guide

| Pages | Topic |
| --- | --- |
| 2–6 | Problem, main results, proof ideas and related work |
| 7–27 and Appendix A | Joint counting, graph compression and the randomized algorithm |
| 28–39 | Forest decomposition, heap selection and the deterministic bound |
| 39–42 | Specified ranks, limitations, extensions and open questions |
| 47–48 | Formal verification, AI methodology and references |

## Formal verification

- [DAG proofs and verification instructions](companion/dag/) include the joint counting
  inequality in Theorem 6 and selected parts of the algorithm analysis.
  The complete time and probability guarantees of Theorem 1 remain open in Lean.
- [Forest proofs](companion/forest-multiselection-lean.zip) are the snapshot identified
  on page 47. The DAG development is a separate supplement.

## Engineering experiments

The [experimental report](experiments/) includes a runnable forest benchmark,
timing data and a Python analysis. The soft-heap prototype lost all 36 main
comparisons. Separate experiments on sorted runs show when avoiding a full
sort can pay off, and when cached keys or overlapping ranges reverse the result.
These measurements do not cover the randomized DAG algorithm.

## Reproducing the paper

Run `bash check-paper.sh` with Bash, GNU coreutils, Info-ZIP and a full
TeX Live installation. It checks the four files in [SHA256SUMS](SHA256SUMS),
compares the archived and standalone TeX sources, then builds the PDF in a
temporary directory. For an exact byte comparison with the published PDF,
run `bash check-paper.sh --exact`. The reference build used TeX Live 2026
on Arch Linux. Changes in TeX packages or fonts can affect the PDF bytes.

The [Lean archive](companion/forest-multiselection-lean.zip) covers the forest
results, including output correctness and abstract operation counts under a
soft-heap contract. Its scope excludes implementation costs and the general
DAG time and probability bounds. To check the proofs, extract the archive and
run `bash verify.sh` inside `forest-multiselection-lean/`. The project pins
Lean and mathlib to 4.24.0. The first build requires Git, Lean with Lake,
network access and several GB of disk space.
