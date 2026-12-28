/* TypeScript file generated from Opened.res by genType. */

/* eslint-disable */
/* tslint:disable */

import * as OpenedJS from './Opened.res.js';

import type {N_d as Far_N_d} from './Far.gen';

import type {mine as Far_mine} from './Far.gen';

import type {t as Far_t} from './Far.gen';

import type {u as Far_u} from './Far.gen';

export type t = number;

export type M_t = string;

export type M_v<a> = a[];

export type u = M_v<M_t>;

export const before: (x:t) => t = OpenedJS.before as any;

export const after: (x:M_t, y:M_v<M_t>) => [M_t, M_v<M_t>] = OpenedJS.after as any;

export const N_inside: (x:Far_t, y:Far_N_d<Far_u<Far_t,Far_mine>>) => [Far_t, Far_N_d<Far_u<Far_t,Far_mine>>] = OpenedJS.N.inside as any;

export const last: (x:M_t) => [M_t, (_1:Far_t, _2:Far_N_d<Far_u<Far_t,Far_mine>>) => [Far_t, Far_N_d<Far_u<Far_t,Far_mine>>]] = OpenedJS.last as any;

export const N: { inside: (x:Far_t, y:Far_N_d<Far_u<Far_t,Far_mine>>) => [Far_t, Far_N_d<Far_u<Far_t,Far_mine>>] } = OpenedJS.N as any;
