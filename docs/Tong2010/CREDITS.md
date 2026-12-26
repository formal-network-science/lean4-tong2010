# Credits

How this formalization was made.

## Who

- Author and maintainer: The-Anh Vu-Le, who asked for the formalization of the paper.
- Formalization: Claude Code 2.1.358, in the VS Code extension, in one session. The model of the main session
  and of the sub-agents was Claude Opus 5.6 (`claude-opus-5-6`).
- Procedure: the [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill, version 4.8.3,
  with the conventions of the collection. The choices that they leave open were made without questions to the
  maintainer: every result on which the claims rest is proved, and each claim that fails as worded is stated in
  the closest correct form.
- Review: no person has reviewed the proofs. Sub-agents other than the writer, all Claude Opus 5.6, checked the
  statements against the paper, compared the proofs with the paper's reasons and with the cited sources, and
  checked the report, with its findings and its account of the literature, against the paper, the sources and
  the Lean code.

## First formalization (2026-12-26)

How it was made:

- The main session read the paper, which has no TeX source, and the works that its claims cite, and wrote the
  inventory of the claims and the statements, with the Challenge.
- A sub-agent compared the statements with the paper. Its corrections were applied, among them the constant in
  the bound below the threshold, and the theorem on immunization was added.
- The main session wrote the proofs, those of the cited results included, the audit, the routes, the Solution,
  the report, the README and the metadata of the submission.
- A second sub-agent compared the proofs with the paper and the cited sources, and recomputed the findings with
  programs of its own. Its corrections concerned docstrings and the wording of the findings.
- A third sub-agent checked the report and the README. It confirmed the findings, and corrected the account of
  the journal version and of later work, and the argument on the threshold itself in Section 11 of the report.
- The main session ran the audit of the axioms, the route check and Comparator.

Figures, from the start (2026-12-26 07:13 PST) to the commit that completes [`REPORT.md`](REPORT.md) (2026-12-26
08:10 PST):

- Elapsed time: 0.95 h.
- Sub-agents: 3, one at a time, with 0.3 h of work in all.

| | Tool calls | Output tokens | Input tokens | Cache reads |
| --- | --- | --- | --- | --- |
| Main session | 223 | 0.37 M | 1.26 M | 28 M |
| Sub-agents | 103 | 0.13 M | 0.66 M | 7 M |

- Model calls: Claude Opus 5.6, 133 by the main session and 44 by sub-agents.

The figures come from the transcript of the session (`session_stats.py` of the skill). Those of the main session
cover everything that it did in that time, those of the sub-agents the three named above. They leave out what
came after that commit: these credits, the metadata of the submission, one work added to the literature section
of the report, and the last checks.
