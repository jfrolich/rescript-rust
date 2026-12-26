/* TypeScript file generated from Use.res by genType. */

/* eslint-disable */
/* tslint:disable */

import {native as nativeNotChecked} from './native';

// In case of type error, check the type of 'native' in 'Use.res' and './native'.
export const nativeTypeChecked: (_1:Flat_free) => number = nativeNotChecked as any;

// Export 'native' early to allow circular import from the '.bs.js' file.
export const native: unknown = nativeTypeChecked as (_1:Flat_free) => number as any;

const UseJS = require('./Use.res.js');

import type {In_t as Flat_In_t} from '@my/flat/src/Flat.gen';

import type {In_t as Main_In_t} from 'entered/src/part/Main.gen';

import type {In_t as Plain_In_t} from 'plain/src/nested/deep/Plain.gen';

import type {In_t as Shape_In_t} from '@my/spaced/src/geo/Shape.gen';

import type {Plain_In_t as Alias_Plain_In_t} from '../src/inner/Alias.gen';

import type {Plain_free as Alias_Plain_free} from '../src/inner/Alias.gen';

import type {Plain_v as Alias_Plain_v} from '../src/inner/Alias.gen';

import type {Shape_In_t as Spaced_Shape_In_t} from 'spaced/Spaced.gen';

import type {Shape_free as Spaced_Shape_free} from 'spaced/Spaced.gen';

import type {Shape_v as Spaced_Shape_v} from 'spaced/Spaced.gen';

import type {free as Flat_free} from '@my/flat/src/Flat.gen';

import type {free as Main_free} from 'entered/src/part/Main.gen';

import type {free as Plain_free} from 'plain/src/nested/deep/Plain.gen';

import type {free as Shape_free} from '@my/spaced/src/geo/Shape.gen';

import type {own as Shape_own} from '../src/inner/Shape.gen';

import type {t as Low_t} from './Low.gen';

import type {t as Lower_t} from 'plain/src/lower.gen';

import type {v as Flat_v} from '@my/flat/src/Flat.gen';

import type {v as Main_v} from 'entered/src/part/Main.gen';

import type {v as Plain_v} from 'plain/src/nested/deep/Plain.gen';

import type {v as Shape_v} from '@my/spaced/src/geo/Shape.gen';

export const plainFree: (x:Plain_free) => Plain_free = UseJS.plainFree as any;

export const plainV: (x:Plain_v<number>) => Plain_v<number> = UseJS.plainV as any;

export const plainIn: (x:Plain_In_t) => Plain_In_t = UseJS.plainIn as any;

export const plainLow: (_1:Low_t) => Low_t = UseJS.plainLow as any;

export const lower: (x:Lower_t) => Lower_t = UseJS.lower as any;

export const spacedFree: (x:Spaced_Shape_free) => Spaced_Shape_free = UseJS.spacedFree as any;

export const spacedV: (x:Spaced_Shape_v<number>) => Spaced_Shape_v<number> = UseJS.spacedV as any;

export const spacedIn: (x:Spaced_Shape_In_t) => Spaced_Shape_In_t = UseJS.spacedIn as any;

export const enteredFree: (x:Main_free) => Main_free = UseJS.enteredFree as any;

export const enteredV: (x:Main_v<number>) => Main_v<number> = UseJS.enteredV as any;

export const enteredIn: (x:Main_In_t) => Main_In_t = UseJS.enteredIn as any;

export const flatFree: (x:Flat_free) => Flat_free = UseJS.flatFree as any;

export const flatV: (x:Flat_v<number>) => Flat_v<number> = UseJS.flatV as any;

export const flatIn: (x:Flat_In_t) => Flat_In_t = UseJS.flatIn as any;

export const mySpacedFree: (x:Shape_free) => Shape_free = UseJS.mySpacedFree as any;

export const mySpacedV: (x:Shape_v<number>) => Shape_v<number> = UseJS.mySpacedV as any;

export const mySpacedIn: (x:Shape_In_t) => Shape_In_t = UseJS.mySpacedIn as any;

export const own: (x:Shape_own) => Shape_own = UseJS.own as any;

export const aliasFree: (x:Alias_Plain_free) => Alias_Plain_free = UseJS.aliasFree as any;

export const aliasV: (x:Alias_Plain_v<number>) => Alias_Plain_v<number> = UseJS.aliasV as any;

export const aliasIn: (x:Alias_Plain_In_t) => Alias_Plain_In_t = UseJS.aliasIn as any;

export const callsNative: (x:Flat_free) => number = UseJS.callsNative as any;
