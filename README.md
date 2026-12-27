# Perfect three-colourings of GP(n,3)

Bowen Zuo and Xiaojuan Luo, East China University of Science and Technology.

The complete statement is GP.Classification in Lean/Contract69.lean. The proof
GP.classification is in Lean/Main69.lean. Colours 1,2,3 correspond to 0,1,2.
False denotes the outer ring. The theorem uses the labelled graph for every n at
least seven. Lean/Catalogue69.lean includes all rotations and checks the counts.
The period field of an empty row is unused.

## Reproduction

Use the locked Lean 4.33.1 toolchain, Git, Python 3.10 or later and Mathlib at
the revisions in Lean/lake-manifest.json. In a new checkout run

    (cd Lean && lake exe cache get)
    python3 -IB verify.py build
    python3 -IB verify.py kernel

With an existing matching cache, link Lean/.lake/packages to that directory
in place of the first command. Start without Lean/.lake/build. The build checks
the Git revisions and tracked dependency files, then compiles each local module
in dependency order. The final command replays each module separately.
No external table is used as an assumption. Source and scripts use Apache-2.0.
Bowen Zuo supplied the ideas, decisions and methods. AI assisted with coding and drafting.
