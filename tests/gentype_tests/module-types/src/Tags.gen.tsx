/* TypeScript file generated from Tags.res by genType. */

/* eslint-disable */
/* tslint:disable */

import * as TagsJS from './Tags.res.js';

export type Inner_t = { readonly tags: "a" | "z" | "b" };

export const Aliased_tags: (x:"a" | "b" | "z") => "a" | "b" | "z" = TagsJS.Aliased.tags as any;

export const Alone_tags: (x:"a" | "b" | "z") => "a" | "b" | "z" = TagsJS.Alone.tags as any;

export const Inner_Of_tags: (x:"a" | "b" | "z") => Array<"a" | "b" | "z"> = TagsJS.Inner.Of.tags as any;

export const Inner_Of_list: (x:"a" | "z" | { NAME: "b"; VAL: number }) => Array<"a" | "z" | { NAME: "b"; VAL: number }> = TagsJS.Inner.Of.list as any;

export const Inner: { Of: { tags: (x:"a" | "b" | "z") => Array<"a" | "b" | "z">; list: (x:"a" | "z" | { NAME: "b"; VAL: number }) => Array<"a" | "z" | { NAME: "b"; VAL: number }> } } = TagsJS.Inner as any;

export const Aliased: { tags: (x:"a" | "b" | "z") => "a" | "b" | "z" } = TagsJS.Aliased as any;

export const Alone: { tags: (x:"a" | "b" | "z") => "a" | "b" | "z" } = TagsJS.Alone as any;
