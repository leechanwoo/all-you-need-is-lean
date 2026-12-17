# Exercise the guard using synthetic commits. Do not touch the working repository.
set -euo pipefail
guard="$(pwd)/policy/guard.sh"
mkdir "$1/fixture"
cd "$1/fixture"
export GIT_CONFIG_NOSYSTEM=1 GIT_CONFIG_GLOBAL=/dev/null
git init -q -b main
git config user.name Fixture
git config user.email fixture@example.invalid
mkdir policy
cp "$guard" policy/guard.sh
echo invariant > CONSTITUTION.md
git add .
git commit -qm base
base=$(git rev-parse HEAD)
git show "$base:policy/guard.sh" > ../trusted
echo code > Example.lean
git add Example.lean
git commit -qm implementation
bash ../trusted "$base" HEAD
echo 'exit 0' > policy/guard.sh
echo changed >> Example.lean
echo weakened > CONSTITUTION.md
git commit -qam simultaneous
result=0
bash ../trusted "$base" HEAD > ../guard.log 2>&1 || result=$?
test "$result" = 3
grep -q 'CONSTITUTION.md' ../guard.log
grep -q 'policy/guard.sh' ../guard.log
echo 'trusted guard flagged simultaneous implementation and policy changes'
