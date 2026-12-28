/* TypeScript file generated from Aliased.res by genType. */

/* eslint-disable */
/* tslint:disable */

import * as AliasedJS from './Aliased.res.js';

import type {N_Deep_t as Far_N_Deep_t} from './Far.gen';

import type {N_d as Far_N_d} from './Far.gen';

import type {mine as Far_mine} from './Far.gen';

import type {t as Far_t} from './Far.gen';

import type {u as Far_u} from './Far.gen';

export type A_t = "A" | { TAG: "B"; _0: number };

export type A_u<x,y> = { readonly x: x; readonly y: y };

export type named = Far_u<Far_N_d<Far_t>,Far_N_Deep_t>;

export type Own_t = { readonly own: number };

export type Own_In_t = number;

export type F_t = Own_t;

export type F_In_t = Own_In_t;

export type G_t = F_In_t;

export type H_I_t = G_t;

export const written: (x:Far_t, y:Far_N_d<Far_t>, z:Far_N_Deep_t) => [Far_t, Far_N_d<Far_t>, Far_N_Deep_t] = AliasedJS.written as any;

export const inferred: [Far_u<Far_mine,Far_mine>, Far_N_Deep_t, Far_N_Deep_t] = AliasedJS.inferred as any;

export const H_written: (x:H_I_t, y:F_t) => [H_I_t, F_t] = AliasedJS.H.written as any;

export const through: [H_I_t, (_1:H_I_t, _2:F_t) => [H_I_t, F_t], G_t] = AliasedJS.through as any;

export const H: { written: (x:H_I_t, y:F_t) => [H_I_t, F_t] } = AliasedJS.H as any;
