(* Typed field readings and their exact dependent payloads survive model
   extension. Every reverse fit uses the already graded old telescope. *)
open Con_leche;;
open Source_nonrecursive_constructor_semantics;;
let SOURCE_GOOD_FIELDS_TRANSFER = prove
 (`!fs S cval env next out phi rho.
   GradedTransfer S cval env next out /\ source_goodFields S cval env phi rho fs ==>
   source_goodFields S next out phi rho fs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_GOOD_FIELDS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_gradedTy S next out phi rho h /\ interp S next out h phi rho=interp S cval env h phi rho`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[GradedTransfer;SOURCE_GRADEDTY];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let SOURCE_GOOD_SPINE_TRANSFER = prove
 (`!fs S cval env next out phi rho xs.
   GradedTransfer S cval env next out /\ source_goodFields S cval env phi rho fs ==>
   (source_spineFit S cval env phi rho fs xs <=> source_spineFit S next out phi rho fs xs)`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_SPINE_FIT];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_GOOD_FIELDS] THEN STRIP_TAC THEN
  SUBGOAL_THEN `interp S next out h phi rho=interp S cval env h phi rho` ASSUME_TAC THENL
   [ASM_MESON_TAC[GradedTransfer;SOURCE_GRADEDTY];ALL_TAC] THEN
  STRUCT_CASES_TAC(ISPEC `xs:V list`(cases "list")) THEN ASM_REWRITE_TAC[SOURCE_SPINE_FIT_NIL;SOURCE_SPINE_FIT_CONS] THEN
  ASM_MESON_TAC[]);;
let SOURCE_GOOD_BOUNDS_TRANSFER = prove
 (`!fs S cval env next out phi rho w.
   GradedTransfer S cval env next out /\ source_goodFields S cval env phi rho fs ==>
   (source_fieldBounds S cval env phi rho w fs <=> source_fieldBounds S next out phi rho w fs)`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_FIELD_BOUNDS];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_GOOD_FIELDS] THEN STRIP_TAC THEN
  SUBGOAL_THEN `interp S next out h phi rho=interp S cval env h phi rho` ASSUME_TAC THENL
   [ASM_MESON_TAC[GradedTransfer;SOURCE_GRADEDTY];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_FIELD_BOUNDS] THEN ASM_MESON_TAC[]);;
let SOURCE_GOOD_TOWER_TRANSFER = prove
 (`!fs S cval env next out phi rho w.
   SetTheory S /\ GradedTransfer S cval env next out /\ source_goodFields S cval env phi rho fs ==>
   source_fieldTower S cval env phi rho w fs=source_fieldTower S next out phi rho w fs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC ST_EXT THEN EXISTS_TAC `S:st_ops` THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[SOURCE_FIELD_TOWER_MEMBERS] THEN ASM_MESON_TAC[SOURCE_GOOD_SPINE_TRANSFER]);;
let SOURCE_CTOR_SEMANTIC_RETAINED = prove
 (`!S cval env next out phi rho hi us ds names holes c q.
   GradedTransfer S cval env next out /\ source_ctorRecordSemantic S cval env phi rho hi us ds names holes c q ==>
   source_gradedTy S next out phi rho(source_readAt hi(SND(q:source_nest_kind list#kexpr))) /\
   interp S next out(source_readAt hi(SND(q:source_nest_kind list#kexpr)))phi rho=interp S cval env(source_readAt hi(SND(q:source_nest_kind list#kexpr)))phi rho /\
   source_goodFields S next out phi rho(source_readCtorFields hi(SND(c:constant_val#num))(SND(q:source_nest_kind list#kexpr))) /\
   (!xs. source_spineFit S cval env phi rho(source_readCtorFields hi(SND(c:constant_val#num))(SND(q:source_nest_kind list#kexpr)))xs <=>
     source_spineFit S next out phi rho(source_readCtorFields hi(SND(c:constant_val#num))(SND(q:source_nest_kind list#kexpr)))xs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_gradedTy S cval env phi rho(source_readAt hi(SND(q:source_nest_kind list#kexpr))) /\
    source_goodFields S cval env phi rho(source_readCtorFields hi(SND(c:constant_val#num))(SND(q:source_nest_kind list#kexpr)))` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CTOR_SEMANTIC_FIELDS];ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[GradedTransfer;SOURCE_GRADEDTY];
    ASM_MESON_TAC[GradedTransfer;SOURCE_GRADEDTY];
    ASM_MESON_TAC[SOURCE_GOOD_FIELDS_TRANSFER];
    ASM_MESON_TAC[SOURCE_GOOD_SPINE_TRANSFER]]);;
let source_typed_field_transfer_theorems=[
 "SOURCE_GOOD_FIELDS_TRANSFER",SOURCE_GOOD_FIELDS_TRANSFER;
 "SOURCE_GOOD_SPINE_TRANSFER",SOURCE_GOOD_SPINE_TRANSFER;
 "SOURCE_GOOD_BOUNDS_TRANSFER",SOURCE_GOOD_BOUNDS_TRANSFER;
 "SOURCE_GOOD_TOWER_TRANSFER",SOURCE_GOOD_TOWER_TRANSFER;
 "SOURCE_CTOR_SEMANTIC_RETAINED",SOURCE_CTOR_SEMANTIC_RETAINED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE TYPED FIELD TRANSFER VERIFIED] %s\n%!" name)source_typed_field_transfer_theorems;;
