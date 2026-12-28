/* TypeScript file generated from Nested.res by genType. */

/* eslint-disable */
/* tslint:disable */

import * as NestedJS from './Nested.res.js';

export type t = { readonly outer: number };

export type M_t = "A" | { TAG: "B"; _0: number };

export type M_N_t<a> = { readonly n: a; readonly m?: number };

export type M_u = M_N_t<M_t>;

export type T_t = string;

export const first: (x:t) => number = NestedJS.first as any;

export const M_around: (x:t) => t = NestedJS.M.around as any;

export const M_own: (x:M_t) => M_t = NestedJS.M.own as any;

export const M_inferred: [M_t, (_1:M_t) => M_t] = NestedJS.M.inferred as any;

export const M_N_written: <k,l>(x:M_N_t<k>, y:l, z:(undefined | number)) => [M_N_t<k>, l, number] = NestedJS.M.N.written as any;

export const M_N_made: <T1>(x:T1) => M_N_t<T1> = NestedJS.M.N.made as any;

export const M_after: M_N_t<M_t> = NestedJS.M.after as any;

export const second: (x:t, y:M_t, z:M_N_t<M_u>) => [t, M_t, M_N_t<M_u>] = NestedJS.second as any;

export const again: [(_1:t) => t, M_N_t<M_t>, M_t] = NestedJS.again as any;

export const third: (x:T_t, y:M_t) => [T_t, M_t] = NestedJS.third as any;

export const M: {
  own: (x:M_t) => M_t; 
  N: {
    written: <k,l>(x:M_N_t<k>, y:l, z:(undefined | number)) => [M_N_t<k>, l, number]; 
    made: <T1>(x:T1) => M_N_t<T1>
  }; 
  around: (x:t) => t; 
  inferred: [M_t, (_1:M_t) => M_t]; 
  after: M_N_t<M_t>
} = NestedJS.M as any;
