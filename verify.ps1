#Requires -Version 7.0
# The offline comparison only needs PowerShell. Builds also need Git and Lean.
# To reuse a previously built, pinned dependency pass -ReuseDependencies.
[CmdletBinding(DefaultParameterSetName='Build')]
param(
  [Parameter(ParameterSetName='Build')] [switch] $ReuseDependencies,
  [Parameter(ParameterSetName='Compare',Mandatory)] [switch] $CheckSourcesOnly
)

$ErrorActionPreference = 'Stop'
$root = $PSScriptRoot
$revision = '8040d1b0888d44f3245d10b0447358fd2f624605'
$upstream = 'https://github.com/Yazum/knrs-counterexamples.git'
$kn = Join-Path $root '.deps/knrs'
$sep = [IO.Path]::PathSeparator
$oldPath = $env:LEAN_PATH
$oldThreads = $env:LEAN_NUM_THREADS
function Assert-CommandSuccess([string]$Action) {
  if ($LASTEXITCODE -ne 0) { throw "$Action failed with status $LASTEXITCODE" }
}
function Test-TheoremAxioms([string]$Report) {
  $report = $Report -replace '\s+', ' '
  foreach ($name in 'separation','counterexample') {
    $hits = [regex]::Matches($report, "'BipartiteCommon\.$name' depends on axioms: \[([^\]]*)\]")
    if ($hits.Count -ne 1) { throw "Expected exactly one axiom report for $name" }
    $axioms = $hits[0].Groups[1].Value -split ',\s*'
    $expected = @('propext','Classical.choice','Quot.sound')
    if (Compare-Object -ReferenceObject $expected -DifferenceObject $axioms -CaseSensitive) {
      throw "Axiom report changed for $name. Inspect the audit log. Found $axioms"
    }
    Write-Output $hits[0].Value
  }
}
Push-Location -LiteralPath $root
try {
  $manifest = Get-Content -Raw -LiteralPath 'lake-manifest.json' | ConvertFrom-Json
  $pins = @($manifest.packages | Where-Object name -eq 'knrs')
  if ($pins.Count -ne 1 -or $pins[0].rev -ne $revision -or $pins[0].url -ne $upstream) {
    throw 'Lake and the verification script disagree about the knrs dependency.'
  }
  if ($CheckSourcesOnly) {
    $entries = Get-Content -LiteralPath 'verification/SHA256SUMS'
    $seen = @{}
    foreach ($line in $entries) {
      if ($line -cnotmatch '^([0-9a-f]{64})  ((?:BipartiteCommon/)?[A-Za-z]+\.lean)$') {
        throw "Invalid checksum entry: $line"
      }
      $file = $Matches[2]
      $expected = $Matches[1]
      if ($seen.ContainsKey($file)) { throw "Duplicate checksum for $file" }
      $seen[$file] = $true
      if ((Get-FileHash -Algorithm SHA256 -LiteralPath $file).Hash -ne $expected) {
        throw "Source differs from the packaged proof: $file"
      }
    }
    $sources = @(Get-ChildItem -File -Filter '*.lean' | ForEach-Object { $_.Name })
    $sources += Get-ChildItem -LiteralPath 'BipartiteCommon' -File -Recurse -Filter '*.lean' |
      ForEach-Object { [IO.Path]::GetRelativePath($root, $_.FullName).Replace('\','/') }
    if ($seen.Count -ne 25) { throw 'Expected the 25 packaged Lean sources.' }
    foreach ($file in $sources) {
      if (!$seen.ContainsKey($file)) { throw "Missing checksum for $file" }
    }
    Test-TheoremAxioms (Get-Content -Raw -LiteralPath 'verification/expected-audit.txt')
    Write-Output "Matched $($seen.Count) sources and checked the expected axiom lists. Lean was not invoked."
    return
  }
  if (!$env:LEAN_NUM_THREADS) { $env:LEAN_NUM_THREADS = '3' }
  $version = lean --version
  Assert-CommandSuccess 'lean --version'
  if ($version -notmatch 'version 4\.30\.0\b') { throw "Unexpected toolchain $version" }
  Write-Output $version
  if (!(Test-Path -LiteralPath $kn)) {
    if ($ReuseDependencies) { throw 'Missing .deps/knrs' }
    New-Item -ItemType Directory -Force -Path (Join-Path $root '.deps') | Out-Null
    git clone --no-checkout $upstream $kn
    Assert-CommandSuccess 'Git clone'
    git -C $kn checkout --detach $revision
    Assert-CommandSuccess 'Checking out the pinned revision'
  }
  $head = git -C $kn rev-parse HEAD
  Assert-CommandSuccess 'Reading revision'
  if ($head -ne $revision) { throw "Unexpected knrs revision $head" }
  git -C $kn diff --exit-code HEAD -- Projects Support lake-manifest.json lakefile.toml lean-toolchain
  Assert-CommandSuccess 'Checking upstream source integrity'
  if (!$ReuseDependencies) {
    Push-Location -LiteralPath $kn
    try {
      lake exe cache get
      Assert-CommandSuccess 'Mathlib cache download'
      lake build Projects.HG.KNRS.TheoremB Projects.HG.KNRS.Examples Projects.HG.KNRS.PathIntegration Support.Kernels.GraphIsomorphism Support.Kernels.IsolatedVertices Support.Kernels.Graphons Support.Kernels.KernelDensityBounds Support.Kernels.FiniteSymmetries Support.Sampling.InjectiveHomDensity
      Assert-CommandSuccess 'Building upstream theorems'
    } finally { Pop-Location }
  }
  $out = Join-Path $root '.lake/verify'
  $lib = Join-Path $out 'lib/lean'
  New-Item -ItemType Directory -Force -Path (Join-Path $lib 'BipartiteCommon') | Out-Null
  $paths = @($lib, (Join-Path $kn '.lake/build/lib/lean'))
  foreach ($p in (Get-Content -Raw -LiteralPath (Join-Path $kn 'lake-manifest.json') | ConvertFrom-Json).packages) {
    $paths += Join-Path $kn ('.lake/packages/'+$p.name+'/.lake/build/lib/lean')
  }
  $env:LEAN_PATH = [string]::Join($sep,$paths)
  $modules = 'Products Colors Moments Rectangle Completion Window Leaves Twelve Walk Average Powers Interpolation Bounds Corners Terms Six Local Sampling Graphons Core Face Deficit Contract'
  $files = @($modules.Split(' ') | ForEach-Object { "BipartiteCommon/$_" }) + @('BipartiteCommon','Audit')
  foreach ($file in $files) {
    $source = Join-Path $root "$file.lean"
    $target = Join-Path $lib "$file.olean"
    $log = Join-Path $out (($file -replace '/','-') + '.log')
    Write-Output "Checking $file"
    & lean -j2 -R $root -o $target $source *> $log
    if ($LASTEXITCODE -ne 0) { Get-Content -LiteralPath $log; throw "Lean rejected $file" }
    if (Select-String -LiteralPath $log -Pattern 'sorryAx|uses .sorry.|Lean\.ofReduceBool|Lean\.trustCompiler') {
      throw "Unexpected dependency in $file"
    }
  }
  Test-TheoremAxioms (Get-Content -LiteralPath $log -Raw)
  Write-Output "Lean checked $($files.Count) files. Both axiom lists match the expected result."
} finally {
  $env:LEAN_PATH = $oldPath
  $env:LEAN_NUM_THREADS = $oldThreads
  Pop-Location
}
