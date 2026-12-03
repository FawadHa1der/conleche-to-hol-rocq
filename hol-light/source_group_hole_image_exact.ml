(* The actual group slot restores its own checked parameter vector.
   Adding later groups preserves this exact syntax, including annotations. *)
open Con_leche;;
open Source_nest_hole_image_prefix;;
open Source_positivity_tree;;
open Source_positivity_derivation;;
open Source_positivity_readback_context;;
open Source_hole_readback;;
open Source_hoist_adequacy;;
open Source_block_shape;;
open Source_block_telescope;;
open Source_canonical_context;;
open Source_nest_records;;
let SOURCE_GROUP_HOLE_IMAGE_EXACT = prove
 (`!ctx prog us ds (grp:(kname#kexpr)list) j p.
   ALL(\e. source_fvarRange e<=source_hiAt ctx(LENGTH(prog:source_nest_hole list)))ds /\ source_nthOption grp j=SOME p ==>
   source_nestHoleImg ctx(source_posGroupStack ctx prog us ds grp)(source_hiAt ctx(LENGTH(prog:source_nest_hole list))+j)=
    SOME(mkAppN(EConst(FST p)us)(MAP(source_replaceFVars(source_nestHoleImg ctx prog))ds))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`REVERSE(MAP(\q:kname#kexpr. SourceNestHole(SourceNestKey(FST q)us ds)
      (source_hiAt ctx(LENGTH(prog:source_nest_hole list))))grp)`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;`j:num`;
    `SourceNestHole(SourceNestKey(FST(p:kname#kexpr))us ds)(source_hiAt ctx(LENGTH(prog:source_nest_hole list)))`]
    SOURCE_NEST_HOLE_IMAGE_PREFIX) THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_REWRITE_TAC[SOURCE_ALL_REVERSE;ALL_MAP;o_DEF;SOURCE_HOLEKEY;SOURCE_KEYARGS;ALL_T];
      ASM_REWRITE_TAC[REVERSE_REVERSE;SOURCE_NTH_OPTION_MAP;SOURCE_OPTION_MAP]];
    REWRITE_TAC[GSYM SOURCE_POS_GROUP_STACK;SOURCE_HOLEKEY;SOURCE_KEYNAME;SOURCE_KEYLEVELS;SOURCE_KEYARGS]]);;
let SOURCE_EXTENDED_GROUP_HOLE_IMAGE_EXACT = prove
 (`!ctx prog prefix us ds (grp:(kname#kexpr)list) j p.
   ALL(\e. source_fvarRange e<=source_hiAt ctx(LENGTH(prog:source_nest_hole list)))ds /\ source_nthOption grp j=SOME p ==>
   source_nestHoleImg ctx(APPEND prefix(source_posGroupStack ctx prog us ds grp))(source_hiAt ctx(LENGTH(prog:source_nest_hole list))+j)=
    SOME(mkAppN(EConst(FST p)us)(MAP(source_replaceFVars(source_nestHoleImg ctx prog))ds))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`prefix:source_nest_hole list`;`ctx:source_nest_ctx`;`source_posGroupStack ctx prog us ds(grp:(kname#kexpr)list)`;
    `source_hiAt ctx(LENGTH(prog:source_nest_hole list))+j`]SOURCE_NEST_HOLE_IMG_APPEND) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[SOURCE_POS_GROUP_STACK_HI;LT_ADD_LCANCEL] THEN ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN];
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC SOURCE_GROUP_HOLE_IMAGE_EXACT THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;
let source_group_hole_image_exact_theorems=[
 "SOURCE_GROUP_HOLE_IMAGE_EXACT",SOURCE_GROUP_HOLE_IMAGE_EXACT;
 "SOURCE_EXTENDED_GROUP_HOLE_IMAGE_EXACT",SOURCE_EXTENDED_GROUP_HOLE_IMAGE_EXACT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE GROUP HOLE IMAGE EXACT VERIFIED] %s\n%!" name)source_group_hole_image_exact_theorems;;
