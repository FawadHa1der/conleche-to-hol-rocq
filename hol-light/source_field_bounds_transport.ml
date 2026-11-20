(* Universe bounds follow the individual dependent domains. Neither
   complete-spine equality nor equality of Pi values is inverted. *)
open Con_leche;;
open Source_field_reading_equality;;
open Source_field_towers;;
open Source_ctor_field_levels;;
let SOURCE_FIELDS_EQUAL_BOUNDS = prove
 (`!fs S cval env phi rho gs. source_fieldsEqual S cval env phi rho fs gs ==>
   !w. source_fieldBounds S cval env phi rho w fs <=> source_fieldBounds S cval env phi rho w gs`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[SOURCE_FIELDS_EQUAL] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_FIELDS_EQUAL] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:kexpr`(X_CHOOSE_THEN `bs:kexpr list` STRIP_ASSUME_TAC)) THEN
  X_GEN_TAC `w:num` THEN ASM_REWRITE_TAC[SOURCE_FIELD_BOUNDS] THEN ASM_MESON_TAC[]);;
let SOURCE_FIELDS_BOUNDS_LEVELS = prove
 (`!fs ks us S cval env phi rho w. ALL(source_exprParams ks)fs /\ LENGTH ks=LENGTH us ==>
   (source_fieldBounds S cval env phi rho w(MAP(source_instantiateLevels ks us)fs) <=>
    source_fieldBounds S cval env(Level_substFn phi ks us)rho w fs)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL;MAP;SOURCE_FIELD_BOUNDS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[SOURCE_INTERP_LEVELS]);;
let SOURCE_CTOR_BOUNDS_LEVELS = prove
 (`!e nf fs body ks us d S cval env phi rho w.
   source_stripPis nf e=SOME(fs,body) /\ source_exprParams ks e /\ LENGTH ks=LENGTH us ==>
   (source_fieldBounds S cval env phi rho w(source_readCtorFields d nf(source_instantiateLevels ks us e)) <=>
    source_fieldBounds S cval env(Level_substFn phi ks us)rho w(source_readCtorFields d nf e))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`e:kexpr`;`nf:num`;`fs:kexpr list`;`body:kexpr`;`ks:kname list`;`us:klevel list`;`d:num`]
    SOURCE_LEVELS_READ_CTOR_FIELDS) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC SOURCE_FIELDS_BOUNDS_LEVELS THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`nf:num`;`e:kexpr`;`fs:kexpr list`;`body:kexpr`]SOURCE_STRIP_PIS_REBUILD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ONCE_REWRITE_TAC[GSYM(ASSUME `source_mkPis fs body=e`);GSYM(ASSUME `LENGTH(fs:kexpr list)=nf`)] THEN
  REWRITE_TAC[SOURCE_READ_CTOR_MK_PIS] THEN MATCH_MP_TAC SOURCE_CLOSED_FIELDS_EXPR_PARAMS THEN
  ASM_MESON_TAC[SOURCE_CTOR_TELESCOPE_PARAMS]);;
let source_field_bounds_transport_theorems=[
 "SOURCE_FIELDS_EQUAL_BOUNDS",SOURCE_FIELDS_EQUAL_BOUNDS;
 "SOURCE_FIELDS_BOUNDS_LEVELS",SOURCE_FIELDS_BOUNDS_LEVELS;
 "SOURCE_CTOR_BOUNDS_LEVELS",SOURCE_CTOR_BOUNDS_LEVELS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FIELD BOUNDS TRANSPORT VERIFIED] %s\n%!" name)source_field_bounds_transport_theorems;;
