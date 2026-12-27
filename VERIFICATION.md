# Verification guide

The article is [available as PDF](paper/gp3.pdf) and [as LaTeX](paper/gp3.tex).
Run pdflatex twice from the paper directory. The manuscript licence is given
[separately](paper/LICENSE.md). The software licence is [Apache-2.0](LICENSE).
The formal statement treats all claims of Theorem 1 as one classification.

| Article | Lean statements and definitions |
| --- | --- |
| Labelled graph and surjectivity | GP.GraphPerfect, GP.neighbors_outer, GP.neighbors_inner, GP.neighbors_card |
| Passage to and from the integers | GP.graphPerfect_iff, GP.graphEquiv, GP.graphEquiv_symm_apply |
| Screening all matrices | GP.Screening.balance, GP.Screening.screen_counts, GP.screen |
| Simultaneous relabelling | GP.renameEquiv |
| Two-sided uniqueness | GP.forward, GP.backward, GP.unique |
| Exhaustion with 13 steps | GP.survives, GP.check_state, GP.sound and GP.finite0 through GP.finite17 |
| Local validity, use of colours, least period | GP.good_sound, GP.all_certified |
| Explicit bases, phase expansion and lengths | GP.catalogue, GP.phases, GP.Certified |
| Graph theorem | GP.labelled_words, GP.labelled_count, GP.classification |

The certificate starts from a state of two outer and six inner colours. A failed step
accepts the elimination of that state. After 13 successful steps the **starting**
state must occur in the proposed list. GP.unique transfers that match to the entire
integer word. GP.good_sound checks both layers, surjectivity and all possible
residue shifts of the proposed word. A graph colouring uses one common phase.
No bound on n is introduced. Each zero row has an empty list and count zero.
The finite lists are ordinary Lean terms checked by the kernel.

The supplementary tables are independent of compilation. From the repository
root run the following commands with Python 3.10 or newer.

    python3 -IB certificate/short.py
    python3 -IB certificate/verify.py certificate

Compare stdout to [the orbit list](evidence/orbits.txt) and the
[second verification](evidence/certificate.log). Rows of the four TSV files
use colours 1 through 3. Their state depth is the number of successful steps
before the first failure. Cycle offsets are zero-based. An empty field marked
by a dash is inapplicable. The exact depths, the independent Python checks
and the historical discussion in Section 4 are supplementary. No reference
or Python output is an assumption of the Lean theorem.

The [build log](evidence/build.log) records the types and transitive axioms
of public definitions and results in Lean/Audit69.lean.
The [kernel log](evidence/kernel.log) records the replay of every local module.
The [run record](evidence/run.json) includes source hashes and dependency revisions.
Only dependencies used cached compiled artifacts. Build commands are in the
[reproduction instructions](README.md). The paper and certificate can be read
without executing any code.
