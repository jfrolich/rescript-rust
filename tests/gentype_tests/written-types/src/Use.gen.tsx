/* TypeScript file generated from Use.res by genType. */

/* eslint-disable */
/* tslint:disable */

import * as UseJS from './Use.res.js';

import type {Same_base as Base_Same_base} from './Base.gen';

import type {afterprops as Declared_afterprops} from './Declared.gen';

import type {afterprops as Opened_afterprops} from './Opened.gen';

import type {againprops as Declined_againprops} from './Declined.gen';

import type {aliasprops as Declared_aliasprops} from './Declared.gen';

import type {beforeprops as Declared_beforeprops} from './Declared.gen';

import type {beforeprops as Opened_beforeprops} from './Opened.gen';

import type {fixedprops as Declared_fixedprops} from './Declared.gen';

import type {namedprops as Declined_namedprops} from './Declined.gen';

import type {privateprops as Declined_privateprops} from './Declined.gen';

import type {writtenprops as Declared_writtenprops} from './Declared.gen';

export const written: React.ComponentType<{
  readonly own: again<number>; 
  readonly other: Base_pair<number,number>; 
  readonly text: Base_text; 
  readonly deep: Base_Inner_deep<number>; 
  readonly through: Base_Same_deep<number>; 
  readonly pinned: Base_constrained<number>; 
  readonly tree: tree<string>; 
  readonly callback: (name:string, count:(undefined | number), _3:number) => r; 
  readonly both: (_1:[number, number]) => void; 
  readonly maybe: (undefined | string); 
  changes?: string
}> = UseJS.written as any;

export const before: React.ComponentType<{ readonly it: (null | undefined | number) }> = UseJS.before as any;

export const after: React.ComponentType<{ readonly it: nullable<number> }> = UseJS.after as any;

export const alias: React.ComponentType<{
  readonly own: again<boolean>; 
  readonly other: Base_pair<boolean,number>; 
  readonly text: Base_text; 
  readonly deep: Base_Inner_deep<boolean>; 
  readonly through: Base_Same_deep<boolean>; 
  readonly pinned: Base_constrained<number>; 
  readonly tree: tree<string>; 
  readonly callback: (name:string, count:(undefined | number), _3:boolean) => r; 
  readonly both: (_1:[number, boolean]) => void; 
  readonly maybe: (undefined | string); 
  changes?: string
}> = UseJS.alias as any;

export const hidden: React.ComponentType<{ readonly hidden: Base_text }> = UseJS.hidden as any;

export const again: React.ComponentType<{ readonly first: number; readonly second: string }> = UseJS.again as any;

export const openBefore: React.ComponentType<{ readonly it: text }> = UseJS.openBefore as any;

export const openAfter: React.ComponentType<{ readonly it: Base_text; readonly deep: Base_Same_deep<Base_text> }> = UseJS.openAfter as any;

export const named: React.ComponentType<{ readonly "other-name": (undefined | string) }> = UseJS.named as any;

export const fixed: React.ComponentType<{ readonly fixed: Base_Same_fixed<Base_Same_base>; readonly held: Base_Same_held<Base_Same_base> }> = UseJS.fixed as any;
