# The tooling of proofBee

- `proof/`: what the hive's judge reads of this project (its kind is `proof`: `docs/proof-judge.md` of Bee-ruche/hive):
  - `project.json`: the manifest: the Lean release the judge's image holds (4.36.0), the statements' names, each
    step's time bound (seconds) and memory bound (MB);
  - `Statements.lean`: the module `Statements`, the definitions and the statements, each a theorem left open; the
    judge compiles it from the project's tip, never from a candidate's tree;
  - `Witnesses.lean`: the satisfiability witnesses of the statements' hypotheses (section 6 of the judge's doc); the
    judge does not read it, the pull requests' check compiles it (`../.github/workflows/judge-check.yml`);
  - `ARCHITECT-NOTES.md`: the architect's reading of each statement against the specification.

  The judge compiles a candidate's one file, `Proofs/<statement>.lean`, in three containers without network: its
  first step compiles it under the list of allowed syntax, its second checks it again with Lean's kernel, compares the
  theorem's type with the statement's and audits its axioms, its third checks it with a second kernel.
- `check.sh`: the quick check of one proof, for who writes it: the judge's own first two steps when it runs in the
  judge's image.
- `sandbox/`: where the project's Lean files are compiled on your machine, and nowhere else.
- `../.github/workflows/judge-check.yml`: on each pull request, the statements and the witnesses compiled in the judge's
  image, every statement of the manifest found as a theorem with its stub, the witnesses free of axioms, and the
  question the judge asks of the tip itself.

## Sandbox

Two forms:

- **The image** (`sandbox/Dockerfile`): the hive proof judge's own base, Lean 4.36.0 held to its digest, and the
  judge's two programs and list of allowed syntax taken from Bee-ruche/hive at the commit `../.github/workflows/hive.yml`
  runs, each file held to its SHA-256 (move both together; the pull requests' check compares them). `AGENTS.md` gives the two commands:
  build the image (with network; it holds nothing of the project), then run the check in it without network, the
  clone mounted read-only.
- **Without Docker** (`sandbox/sans-docker.sh <command>`, Linux): no network, none of your environment, an empty
  home; the work tree is the one writable place, but for its guarded paths, read-only there: `.git` (its history
  only), `.github`, `.claude`, `.mcp.json`, `AGENTS.md`, `CLAUDE.md`, what the project's settings protect (`bee/`,
  `README.md`, `LICENSE`, `.gitignore`), the settings (`hive/`) and `.gitattributes`. A proof, `Proofs/<statement>.lean`,
  is the command's to write. It shows the machine's own `/usr`: it serves this project only where Lean 4.36.0 lives
  there, and it cannot apply the judge's list of allowed syntax, which only the judge's image holds. After a run,
  treat what stays writable as untrusted: the rest of the tree, and any new path.
