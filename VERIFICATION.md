# Verifying the proof

[Main theorem](BipartiteCommon.lean) · [Audit source](Audit.lean) · [Expected output](verification/expected-audit.txt) · [Source hashes](verification/SHA256SUMS)

## Choose a verification method

| Goal | Method | Requirements |
| --- | --- | --- |
| Work on the theorem or inspect it in an editor | [Lake](#lake) | Git and elan |
| Recompile all 25 sources and check the final axiom lists automatically | [PowerShell](#powershell) | Git, elan and PowerShell 7 |
| Compare files with the packaged proof without building | [Offline comparison](#check-the-packaged-files-offline) | PowerShell 7 or GNU coreutils |

Use one build method per checkout to avoid downloading dependencies twice. Both use [elan](https://lean-lang.org/install/) and require network access for the first build. On Windows, use a short project path. Run commands from the project root.

### Lake

~~~sh
elan toolchain install leanprover/lean4:v4.30.0
lake exe cache get
lake build
lake env lean Audit.lean
~~~

The [Lake configuration](lakefile.toml) declares the upstream project and the [manifest](lake-manifest.json) locks its transitive dependencies. Lake puts dependencies under `.lake/packages/`. The default target builds `BipartiteCommon` and its imports. The final command prints the theorem and axiom reports for manual inspection. To include the two auxiliary modules outside the theorem’s import chain, also run `lake build BipartiteCommon.Local BipartiteCommon.Window`.

### PowerShell

The [PowerShell 7](https://github.com/PowerShell/PowerShell) workflow follows the original verification order. It uses its own dependency directory and checks both final reports automatically.

~~~powershell
elan toolchain install leanprover/lean4:v4.30.0
pwsh -File ./verify.ps1
~~~

The [script](verify.ps1) checks the Lean version, clones the dependency into `.deps/knrs` if absent, verifies its revision and checks tracked source changes. It fetches Mathlib artifacts, builds the required upstream modules and compiles all 23 local supporting modules, followed by `BipartiteCommon.lean` and `Audit.lean`. Logs and local compiled files go under `.lake/verify/`. A nonzero exit indicates failure.

To recompile the local proof after a successful dependency build, run

~~~powershell
pwsh -File ./verify.ps1 -ReuseDependencies
~~~

This mode trusts existing compiled dependencies. Use the full command in a fresh copy for independent reproduction. If the script stops during a local proof check, the last module named in the terminal has a corresponding log in `.lake/verify/`. For example, see `.lake/verify/BipartiteCommon-Six.log` for the expansion.

## Check the result

The audit prints the type of `BipartiteCommon.counterexample`. Read the quantifiers carefully. A single finite bipartite graph must work for **every** test graphon in the commonness inequality and **some** graphon in the strict deficit inequality. The commonness inequality is multiplied by $2^m$ on both sides. The theorem `BipartiteCommon.separation` also gives failure for a finite simple host.

The expected final lines are

~~~text
'BipartiteCommon.separation' depends on axioms: [propext, Classical.choice, Quot.sound]
'BipartiteCommon.counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

These are propositional extensionality, classical choice and quotient soundness. The reports include dependencies of imported theorems. An unexpected axiom such as `sorryAx`, a missing report, or a Lean error means the check has failed. The separate `cycleCount` check verifies only the decimal expansion of $N$.

## Check the packaged files offline

~~~powershell
pwsh -File ./verify.ps1 -CheckSourcesOnly
~~~

This checks the 25 source hashes, the expected axiom lists and the agreement of the Lake manifest with the script’s upstream pin. It requires only PowerShell 7. On systems with GNU coreutils, `sha256sum -c verification/SHA256SUMS` verifies just the listed files. Hashes identify the packaged source bytes. They do not check mathematical correctness or authenticate the package.

The [expected output](verification/expected-audit.txt) is a reference for comparison. Run the audit above to obtain a fresh result for this checkout.

## Dependency pins

| Component | Version or source |
| --- | --- |
| Lean | [4.30.0](lean-toolchain) |
| Mathlib | [c5ea00351c28e24afc9f0f84379aa41082b1188f](https://github.com/leanprover-community/mathlib4/tree/c5ea00351c28e24afc9f0f84379aa41082b1188f) |
| Li–Xu formalization | [8040d1b0888d44f3245d10b0447358fd2f624605](https://github.com/Yazum/knrs-counterexamples/tree/8040d1b0888d44f3245d10b0447358fd2f624605) |

The [upstream manifest](https://github.com/Yazum/knrs-counterexamples/blob/8040d1b0888d44f3245d10b0447358fd2f624605/lake-manifest.json) fixes Mathlib and its dependencies. The imported [Theorem B](https://github.com/Yazum/knrs-counterexamples/blob/8040d1b0888d44f3245d10b0447358fd2f624605/Projects/HG/KNRS/TheoremB.lean) supplies the density limits used in [Deficit](BipartiteCommon/Deficit.lean). To check the meaning of the formal statement, inspect the upstream definitions of [graphons](https://github.com/Yazum/knrs-counterexamples/blob/8040d1b0888d44f3245d10b0447358fd2f624605/Support/Kernels/Graphons.lean), [kernel density](https://github.com/Yazum/knrs-counterexamples/blob/8040d1b0888d44f3245d10b0447358fd2f624605/Support/Kernels/KernelDensity.lean) and [kernel mean](https://github.com/Yazum/knrs-counterexamples/blob/8040d1b0888d44f3245d10b0447358fd2f624605/Support/Kernels/KernelAnalytic.lean).
