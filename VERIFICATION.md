# Verification

The seven declarations in [config.json](config.json) were checked together with Lean 4.36.0, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9. The project pins Mathlib at fc4f59e577feb1a4956671bc04ac18aaaf8cd842.

## Source and statement checks

The Windows build used `lake build` on the project root. [Audit.lean](Audit.lean) restates each challenge as an example and supplies the corresponding proof term. The [build log](verification/build.log) includes all seven axiom reports. Only the seven placeholders in Challenge.lean use sorry. The proof modules contain none.

## Comparator replay

**Accepted, exit code 0.** See the [Comparator log](verification/comparator.log).

Both exports were generated from the above build with the toolchain's own leanexport. The extra kernel declarations follow the [upstream test for export mode](https://github.com/leanprover/lean4/blob/v4.36.0/tests/lake/tests/comparator-from-export/test.sh). These are the PowerShell commands used to select declarations.

```powershell
$names=(Get-Content config.json -Raw | ConvertFrom-Json).theorem_names
$targets=$names+("propext Quot.sound Classical.choice Quot Quot.mk Quot.lift Quot.ind Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam" -split ' ')
foreach ($mod in 'Challenge','Solution') {
  lake env leanexport $mod -- @targets > ".lake/$mod.export"
  if ($LASTEXITCODE -ne 0) {exit $LASTEXITCODE}
  Get-Item ".lake/$mod.export" | Format-Table Name,Length
}
```

The exports were copied to Ubuntu 24.04 under WSL2. SHA-256 digests matched on Windows and Linux. [The digest file](verification/export-digests.txt) records the inputs for this run. The two exports total about 480 MB and are omitted from the source archive.

The Linux toolchain had the same Lean version and commit. Bubblewrap 0.9.0 was on PATH. The command in the replay directory was

```sh
lake comparator --config config.json \
  --challenge-from-export Challenge.export \
  --solution-from-export Solution.export
```

This checks the named targets in the submitted exports with the standard Lean kernel and the configured axiom allowlist. Export mode does not independently establish the link between an export and a particular source tree. A reviewer who wants Comparator to build from source can run `lake comparator --config config.json` in a fresh Linux checkout with the pinned toolchain and working bubblewrap. No optional external kernels were requested.

