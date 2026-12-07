// rubiks-cube-solver-01 entry: min2phase two-phase solver (Chen Shuang's algorithm, MIT), deterministic
// node-budgeted search, no clock. Solves every instance of the set in one run.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { initTables, solveCube } from './min2phase.mjs';

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
initTables();
for (const id of readdirSync(I).sort()) {
  const facelets = readFileSync(join(I, id, 'cube.txt'), 'utf8').trim();
  const { moves, error } = solveCube(facelets, 2000);
  if (error) throw new Error(`${id}: ${error}`);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), moves.join(' ') + '\n');
}
