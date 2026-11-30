import { fee } from "./pricing";

/** The price a customer pays: the capped fee plus a flat charge. */
export function total(amount: number): number {
  return fee(amount) + 10;
}
