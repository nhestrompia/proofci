// Vendored from remeda (MIT, see LICENSE-remeda.md): src/divide.ts, trimmed to
// the `number` overloads — the `bigint` pair needs bigint arithmetic the subset
// does not model.
import { purry2 } from "./internal/purryByArity";

export function divide(value: number, divisor: number): number;
export function divide(divisor: number): (value: number) => number;

export function divide(
  valueOrDivisor: number,
  divisor?: number,
): unknown {
  return purry2(
    divideImplementation,
    arguments.length,
    valueOrDivisor,
    divisor,
  );
}

const divideImplementation = (value: number, divisor: number): number =>
  value / divisor;
