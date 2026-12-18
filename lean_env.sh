# Source this helper from the verification scripts after changing to the repository.
# LEAN_ENV can point to a local installation or the Physics Commons image.
envdir=${LEAN_ENV:-/opt/lean-env}
if [[ -x "$envdir/toolchain/bin/lean" ]]; then
  export PATH="$envdir/toolchain/bin:$PATH"
elif [[ -x "$envdir/elan/toolchains/leanprover--lean4---v4.35.0/bin/lean" ]]; then
  export PATH="$envdir/elan/toolchains/leanprover--lean4---v4.35.0/bin:$PATH"
fi
mathlib=${MATHLIB_DIR:-"$envdir/mathlib4"}
packages="$mathlib/.lake/packages"
if [[ -z ${MATHLIB_DIR:-} && ! -d "$mathlib" ]]; then
  packages="$envdir/PhysLean/.lake/packages"
  mathlib="$packages/mathlib"
fi
if [[ ! -f "$mathlib/.lake/build/lib/lean/Mathlib.olean" ]]; then
  echo 'Set MATHLIB_DIR to a built Mathlib v4.35.0 checkout.' >&2
  exit 1
fi
export LEAN_PATH="$mathlib/.lake/build/lib/lean"
for package in "$packages"/*; do
  if [[ -d "$package/.lake/build/lib/lean" ]]; then
    export LEAN_PATH="$LEAN_PATH:$package/.lake/build/lib/lean"
  fi
done
