(* Extending a restored hole stack keeps an earlier key's parameter
   readings and valuation tail unchanged. This identifies owner frames
   even when the same tree occurs at several forest positions. *)
open Con_leche;;
open Source_partial_reading;;
open Source_nest_readback;;
open Source_hole_readback;;
open Source_nested_image_closure;;
open Source_recursive_frame_shift;;
open Source_stored_group_relation;;
let SOURCE_READBACK_FRAME_TAIL = prove
 (`!S cval env phi f ds dt target.
   source_dropFrame ds(source_readbackFrame S cval env phi f ds dt target)=source_dropFrame dt target`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_READBACK_FRAME] THEN
  MP_TAC(SPECL[`list_of_seq(\i. interp S cval env(source_readAt dt(source_partialImage f i))phi target)ds`;
    `source_dropFrame dt(target:num->V)`]SOURCE_DROP_FRAME_CONS) THEN REWRITE_TAC[LENGTH_LIST_OF_SEQ]);;
let SOURCE_NEST_READBACK_SUFFIX_READING = prove
 (`!S cval env phi ctx prog prefix dt target e.
   source_nestStackClosed prog /\ source_nestStackClosed(APPEND prefix prog) /\
   ALL(\a. source_bvarBound a=0)(source_ctxParams ctx) /\
   source_fvarRange e<=source_hiAt ctx(LENGTH prog) /\ source_bvarBound e=0 ==>
   interp S cval env(source_readAt(source_hiAt ctx(LENGTH(APPEND prefix prog)))e)phi
     (source_readbackFrame S cval env phi(source_nestHoleImg ctx(APPEND prefix prog))
       (source_hiAt ctx(LENGTH(APPEND prefix prog)))dt target)=
   interp S cval env(source_readAt(source_hiAt ctx(LENGTH prog))e)phi
     (source_readbackFrame S cval env phi(source_nestHoleImg ctx prog)(source_hiAt ctx(LENGTH prog))dt target)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_fvarRange e<=source_hiAt ctx(LENGTH(APPEND(prefix:source_nest_hole list)prog))` ASSUME_TAC THENL
   [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `source_hiAt ctx(LENGTH(prog:source_nest_hole list))` THEN
    ASM_REWRITE_TAC[SOURCE_HI_AT;LENGTH_APPEND;GSYM ADD_ASSOC;LE_ADD_LCANCEL;LE_ADDR];ALL_TAC] THEN
  MP_TAC(SPECL[`e:kexpr`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
    `ctx:source_nest_ctx`;`APPEND(prefix:source_nest_hole list)prog`;
    `source_hiAt ctx(LENGTH(APPEND(prefix:source_nest_hole list)prog))`;`dt:num`;`target:num->V`;`[]:V list`]
      SOURCE_NEST_READBACK_READING) THEN
  ASM_REWRITE_TAC[LENGTH;LE_REFL;SOURCE_CONS_VALUES;GSYM SOURCE_READ_AT] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`e:kexpr`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
    `ctx:source_nest_ctx`;`prog:source_nest_hole list`;`source_hiAt ctx(LENGTH(prog:source_nest_hole list))`;
    `dt:num`;`target:num->V`;`[]:V list`]SOURCE_NEST_READBACK_READING) THEN
  ASM_REWRITE_TAC[LENGTH;LE_REFL;SOURCE_CONS_VALUES;GSYM SOURCE_READ_AT] THEN
  ASM_SIMP_TAC[SOURCE_NEST_HOLE_REPLACE_APPEND] THEN ASM_MESON_TAC[SOURCE_NEST_HOLE_REPLACE_APPEND]);;
let SOURCE_NEST_READBACK_SUFFIX_KEY_FRAME = prove
 (`!S cval env phi ctx prog prefix dt target ds.
   source_nestStackClosed prog /\ source_nestStackClosed(APPEND prefix prog) /\
   ALL(\a. source_bvarBound a=0)(source_ctxParams ctx) /\
   ALL(\a. source_bvarBound a=0 /\ source_fvarRange a<=source_hiAt ctx(LENGTH prog))ds ==>
   source_groupKeyFrame S cval env phi(source_hiAt ctx(LENGTH(APPEND prefix prog)))ds
    (source_readbackFrame S cval env phi(source_nestHoleImg ctx(APPEND prefix prog))
     (source_hiAt ctx(LENGTH(APPEND prefix prog)))dt target)=
   source_groupKeyFrame S cval env phi(source_hiAt ctx(LENGTH prog))ds
    (source_readbackFrame S cval env phi(source_nestHoleImg ctx prog)(source_hiAt ctx(LENGTH prog))dt target)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_GROUP_KEY_FRAME;SOURCE_READBACK_FRAME_TAIL] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC MAP_EQ THEN BETA_TAC THEN REWRITE_TAC[GSYM ALL_MEM] THEN
  X_GEN_TAC `e:kexpr` THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_NEST_READBACK_SUFFIX_READING THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ALL_MEM]);;
let source_readback_suffix_theorems=[
 "SOURCE_READBACK_FRAME_TAIL",SOURCE_READBACK_FRAME_TAIL;
 "SOURCE_NEST_READBACK_SUFFIX_READING",SOURCE_NEST_READBACK_SUFFIX_READING;
 "SOURCE_NEST_READBACK_SUFFIX_KEY_FRAME",SOURCE_NEST_READBACK_SUFFIX_KEY_FRAME];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE READBACK SUFFIX VERIFIED] %s\n%!" name)source_readback_suffix_theorems;;
