/* TypeScript file generated from Aliases.res by genType. */

/* eslint-disable */
/* tslint:disable */

import * as AliasesJS from './Aliases.res.js';

import type {In_t as Main_In_t} from 'entered/src/part/Main.gen';

import type {In_t as Plain_In_t} from 'plain/src/nested/deep/Plain.gen';

import type {Shape_In_t as Spaced_Shape_In_t} from 'spaced/Spaced.gen';

import type {Shape_free as Spaced_Shape_free} from 'spaced/Spaced.gen';

import type {Shape_v as Spaced_Shape_v} from 'spaced/Spaced.gen';

import type {free as Plain_free} from 'plain/src/nested/deep/Plain.gen';

import type {free as Shape_free} from '@my/spaced/src/geo/Shape.gen';

import type {v as Flat_v} from '@my/flat/src/Flat.gen';

import type {v as Plain_v} from 'plain/src/nested/deep/Plain.gen';

export const plain: (x:Plain_free, y:Plain_v<Plain_In_t>) => [Plain_free, Plain_v<Plain_In_t>] = AliasesJS.plain as any;

export const spaced: (x:Spaced_Shape_free, y:Spaced_Shape_In_t) => [Spaced_Shape_free, Spaced_Shape_In_t] = AliasesJS.spaced as any;

export const Nested_nested: (x:Flat_v<Shape_free>, y:Main_In_t, z:Spaced_Shape_v<Plain_In_t>) => [Flat_v<Shape_free>, Main_In_t, Spaced_Shape_v<Plain_In_t>] = AliasesJS.Nested.nested as any;

export const through: (_1:Flat_v<Shape_free>, _2:Main_In_t, _3:Spaced_Shape_v<Plain_In_t>) => [Flat_v<Shape_free>, Main_In_t, Spaced_Shape_v<Plain_In_t>] = AliasesJS.through as any;

export const Nested: { nested: (x:Flat_v<Shape_free>, y:Main_In_t, z:Spaced_Shape_v<Plain_In_t>) => [Flat_v<Shape_free>, Main_In_t, Spaced_Shape_v<Plain_In_t>] } = AliasesJS.Nested as any;
