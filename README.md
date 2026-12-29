# Online Multiselection under Partial Information

> [!IMPORTANT]
> **On any comparison DAG**, online multiselection takes **$O(n+m+\log M)$ total time with high probability**. The algorithm always returns the correct labels.
>
> **On rooted forests**, we achieve **$\Theta(n+\log M)$ deterministic worst-case time**, which is optimal.
>
> We start with $n$ distinct keys and $m$ known comparisons. Each request asks for the $b$ smallest remaining keys in any order. **$M$ counts the possible sequences of unordered batches** for the requested sizes.

**[Read the preprint (PDF, 48 pages)](online-multiselection.pdf)** · [TeX](online-multiselection.tex) · [Source archive](online-multiselection-source.zip) · [DAG proofs](companion/dag/) · [Forest proofs](companion/forest-multiselection-lean.zip) · [Experiments](experiments/)

**OpenAI Codex** contributed substantially to the problem formulation, algorithm design, proofs, and writing. Independent human verification is pending. See the AI methodology statement on page 47.

## Why counting batch answers matters

The algorithm must return the current batch before learning the next batch size.
Future requests can depend on earlier answers.
Two compatible total orders give the same answer whenever they differ only
within batches.

**A sparse DAG can allow $2^{\Theta(n\log n)}$ total orders yet force a single
batch sequence.** On this family, $m=O(n)$ and $M=1$, so the time bound is
linear with high probability. Fully sorting the same keys requires
$\Omega(n\log n)$ comparisons in the worst case.

Figure 1 on page 3 gives the construction. Place a separator between each
pair of consecutive groups of $k$ keys. Every key in the earlier group
precedes the separator, which precedes every key in the next group.
With $k$ groups there are $(k!)^k$ compatible orders. Request each group
as one batch and each separator alone. All those orders give the same output.

## Results

Both bounds include preprocessing and writing all $n$ labels on a comparison
word RAM. Neither algorithm needs to compute $M$.

- **The DAG algorithm (Theorem 1)** uses $O(n+m)$ working words. For each graph
  and compatible key order fixed before sampling, a single event of probability
  at least $1-O(n^{-3})$ gives the time bound simultaneously for every request
  sequence exhausting the input. This is an asymptotic result. The construction
  falls back to sorting for $n < 2^{2^{27}}$ (pp. 2 and 25).
- **The forest algorithm (Theorem 2)** uses $O(n)$ auxiliary words.
  Fix a forest and the batch sizes. Every deterministic comparison tree needs
  at least $\lceil\log_2 M\rceil$ comparisons on some compatible order,
  in addition to the $n$ label writes. Each component may orient its edges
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
