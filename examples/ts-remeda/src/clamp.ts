import { purry2 } from "./internal/purryByArity";

type Limits = {
  readonly min?: number;
  readonly max?: number;
};

/**
 * Clamp the given value within the inclusive min and max bounds.
 *
 * @signature
 *    clamp(value, { min, max });
 * @dataFirst
 */
export function clamp(value: number, limits: Limits): number;

/**
 * Clamp the given value within the inclusive min and max bounds.
 *
 * @signature
 *    clamp({ min, max })(value);
 * @dataLast
 */
export function clamp(limits: Limits): (value: number) => number;

export function clamp(
  valueOrLimits: number | Limits,
  limits?: Limits,
): unknown {
  return purry2(clampImplementation, arguments.length, valueOrLimits, limits);
}

// Adapted from remeda: the model takes `limits` as a named parameter because
// destructured parameters are outside the supported subset.
const clampImplementation = (value: number, limits: Limits): number =>
  limits.min !== undefined && value < limits.min
    ? limits.min
    : limits.max !== undefined && value > limits.max
      ? limits.max
      : value;
