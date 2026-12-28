/* TypeScript file generated from Rebound.res by genType. */

/* eslint-disable */
/* tslint:disable */

import * as ReboundJS from './Rebound.res.js';

export type M_t = { readonly m: number };

export type N_t = { readonly n: string };

export type N_M_t = { readonly inner: number };

export type K_M_t = N_M_t;

export const N_x: (y:N_M_t, z:N_t) => [N_M_t, N_t] = ReboundJS.N.x as any;

export const x: [(_1:N_M_t, _2:N_t) => [N_M_t, N_t], (_1:M_t) => number] = ReboundJS.x as any;

export const K_x: (y:K_M_t, z:N_t) => [K_M_t, N_t] = ReboundJS.K.x as any;

export const K: { x: (y:K_M_t, z:N_t) => [K_M_t, N_t] } = ReboundJS.K as any;

export const N: { x: (y:N_M_t, z:N_t) => [N_M_t, N_t] } = ReboundJS.N as any;
