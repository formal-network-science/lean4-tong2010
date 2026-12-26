# The results from prior work

The results of other works on which the paper's claims rest. One directory per source,
`Tong2010/External/<Source>/`, with modules `Tong2010.External.<Source>.…`, declarations in the namespace
`External.<Source>`, and a README that gives the source, the statement, the argument that proves it, and how the
paper uses it. Each result is stated in its source's terms and proved. These modules import Mathlib,
[`Tong2010/Basic/`](../Basic) and the libraries this repository requires, never the paper's library.

| Directory | Result | Where the paper uses it |
| --- | --- | --- |
| [`Tong2010/External/Chakrabarti2008/`](Chakrabarti2008) | the epidemic threshold `1 / λ` of the SIS model, and of the SIR model | Section 3.2, Section 6.2.2, footnote 6 |
| [`Tong2010/External/Kleinberg1999/`](Kleinberg1999) | the convergence of the weights of HITS | footnote 7 |

A source that another repository of the collection already formalizes (lean4-netsci, a hub's library, or the
repository of a paper) is not formalized again: its statement here is proved from that repository's theorem
(lean4-netsci, docs/CONVENTIONS.md, Sections 4 and 6).
