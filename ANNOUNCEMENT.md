# Perfect three-colourings of GP(n,3) — Periods and labelled counts

Bowen Zuo and Xiaojuan Luo · East China University of Science and Technology
Version 1.0.0 · AlexZander-666/gp3-perfect-three-colourings

For every n ≥ 7, the only realizable quotient matrices up to simultaneous
relabelling are 120/111/021 and 012/102/111 when 4 divides n, and
120/102/021 and 030/102/012 when 5 divides n. Both pairs occur when 20 divides n.
For the fixed matrices in that order, the nonzero labelled counts are 12, 12, 15 and 10.
The paper lists all joint phases, proves the other cases empty and identifies
the earlier constructions and divisibility results.

[Paper](https://github.com/AlexZander-666/gp3-perfect-three-colourings/blob/cb8a612d5bd16968e890ed10bbbd320b068489a1/paper/gp3.pdf) · [TeX](https://github.com/AlexZander-666/gp3-perfect-three-colourings/blob/cb8a612d5bd16968e890ed10bbbd320b068489a1/paper/gp3.tex) · [Reproduction and scope](https://github.com/AlexZander-666/gp3-perfect-three-colourings/blob/cb8a612d5bd16968e890ed10bbbd320b068489a1/VERIFICATION.md)

Theorem 1 (gp3-labelled-classification) is proved by GP.classification with type
GP.Classification. Its statement includes the labelled graph, simultaneous
renaming, period conditions, all word pairs and the zero cases.

- [Source S](https://github.com/AlexZander-666/gp3-perfect-three-colourings/blob/95b4dcf94e48dcd08e2ab8bac15a7ee5da02e1b7/Lean/Main69.lean)
- [Statement](https://github.com/AlexZander-666/gp3-perfect-three-colourings/blob/95b4dcf94e48dcd08e2ab8bac15a7ee5da02e1b7/Lean/Contract69.lean)
- [Verification V](https://github.com/AlexZander-666/gp3-perfect-three-colourings/blob/cb8a612d5bd16968e890ed10bbbd320b068489a1/evidence/run.json)
- [Kernel replay](https://github.com/AlexZander-666/gp3-perfect-three-colourings/blob/cb8a612d5bd16968e890ed10bbbd320b068489a1/evidence/kernel.log)

The software is licensed under Apache-2.0 and the paper under CC BY 4.0.
Bowen Zuo supplied the ideas, decisions and methods. AI assisted with coding and drafting.
