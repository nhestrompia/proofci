import { purry2 } from "./internal/purryByArity";

/**
 * Joins the elements of the array, with the provided glue string in between
 * every two elements.
 *
 * @signature
 *    join(data, glue);
 * @dataFirst
 */
export function join(data: string[], glue: string): string;

/**
 * Joins the elements of the array, with the provided glue string in between
 * every two elements.
 *
 * @signature
 *    join(glue)(data);
 * @dataLast
 */
export function join(glue: string): (data: string[]) => string;

export function join(
  dataOrGlue: string[] | string,
  glue?: string,
): unknown {
  return purry2(joinImplementation, arguments.length, dataOrGlue, glue);
}

const joinImplementation = (data: string[], glue: string): string =>
  data.join(glue);
