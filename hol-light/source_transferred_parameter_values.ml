(* Fitted generated parameters retain their values while the graph recursors
   are installed and while the runtime base below the prefix changes. *)
open Con_leche;;
open Source_generated_parameter_grading;;
open Source_prefix_reading_grading;;
let SOURCE_PREFIX_PARAMETERS_TRANSFER = prove
 (`!S cval env next out phi prefix base rho es.
   GradedTransfer S cval env next out /\
   ALL(\e. source_fvarRange e<=LENGTH(prefix:V list) /\ source_bvarBound e=0 /\
     GradedDenoted S cval env(source_readAt(LENGTH prefix)e)phi(source_consValues prefix base))es ==>
   ALL(\e. GradedDenoted S next out(source_readAt(LENGTH prefix)e)phi(source_consValues prefix rho) /\
     interp S next out(source_readAt(LENGTH prefix)e)phi(source_consValues prefix rho)=
     interp S cval env(source_readAt(LENGTH prefix)e)phi(source_consValues prefix base))es`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[GSYM ALL_MEM] THEN
  X_GEN_TAC `e:kexpr` THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_fvarRange e<=LENGTH(prefix:V list) /\ source_bvarBound e=0 /\
    GradedDenoted S cval env(source_readAt(LENGTH prefix)e)phi(source_consValues prefix base)`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[ALL_MEM];ALL_TAC] THEN
  SUBGOAL_THEN `GradedDenoted S next out(source_readAt(LENGTH prefix)e)phi(source_consValues prefix base) /\
    interp S next out(source_readAt(LENGTH prefix)e)phi(source_consValues prefix base)=
    interp S cval env(source_readAt(LENGTH prefix)e)phi(source_consValues prefix base)`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[GradedTransfer];ALL_TAC] THEN
  MP_TAC(SPECL[`e:kexpr`;`prefix:V list`;`S:st_ops`;`next:kname->(kname->num)->V`;`out:kenv`;
    `phi:kname->num`;`rho:num->V`;`base:num->V`]SOURCE_PREFIX_READING_GRADED) THEN
  MP_TAC(SPECL[`e:kexpr`;`prefix:V list`;`S:st_ops`;`next:kname->(kname->num)->V`;`out:kenv`;
    `phi:kname->num`;`rho:num->V`;`base:num->V`]SOURCE_PREFIX_READING_BASE) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;
let SOURCE_FITTED_PARAMETERS_TRANSFER = prove
 (`!g c slot fvs major ty S cval env next out phi base prefix indices rho.
   GradedTransfer S cval env next out /\
   source_generationReady g /\ source_motiveSlot(SourceClassRead(source_genSlots g)[])c=SOME slot /\
   source_genMajor g c(LENGTH(source_genPrefix g))=SOME(fvs,major) /\ source_classGenRecTy g c=SOME ty /\
   GradedDenoted S cval env(source_readAt 0 ty)phi base /\
   source_spineFit S cval env phi base(source_readFields 0(source_genPrefix g))prefix /\
   source_spineFit S cval env phi(source_consValues prefix base)
    (source_readFields(LENGTH(source_genPrefix g))(MAP source_fvarTypeD fvs))indices ==>
   ALL(\e. GradedDenoted S next out(source_readAt(LENGTH(source_genPrefix g))e)phi(source_consValues prefix rho) /\
     interp S next out(source_readAt(LENGTH(source_genPrefix g))e)phi(source_consValues prefix rho)=
     interp S cval env(source_readAt(LENGTH(source_genPrefix g))e)phi(source_consValues prefix base))
     (source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(prefix:V list)=LENGTH(source_genPrefix g)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`source_readFields 0(source_genPrefix g)`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;
      `phi:kname->num`;`base:num->V`;`prefix:V list`]SOURCE_SPINE_FIT_LENGTH) THEN
    ASM_REWRITE_TAC[SOURCE_READ_FIELDS_LENGTH];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\a. GradedDenoted S cval env(source_readAt(LENGTH(source_genPrefix g))a)phi(source_consValues prefix base))
    (source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor))` ASSUME_TAC THENL
   [MP_TAC(SPECL(List.map(vsubst[`base:num->V`,`rho:num->V`])
      (fst(strip_forall(concl SOURCE_READY_RECURSOR_PARAMETERS_GRADED))))SOURCE_READY_RECURSOR_PARAMETERS_GRADED) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN MATCH_ACCEPT_TAC];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`next:kname->(kname->num)->V`;`out:kenv`;
    `phi:kname->num`;`prefix:V list`;`base:num->V`;`rho:num->V`;
    `source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)`]SOURCE_PREFIX_PARAMETERS_TRANSFER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`]SOURCE_READY_CLASS_ARGUMENT_BOUNDS) THEN
  ASM_REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[ALL_MEM]);;
let source_transferred_parameter_values_theorems=[
 "SOURCE_PREFIX_PARAMETERS_TRANSFER",SOURCE_PREFIX_PARAMETERS_TRANSFER;
 "SOURCE_FITTED_PARAMETERS_TRANSFER",SOURCE_FITTED_PARAMETERS_TRANSFER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE TRANSFERRED PARAMETER VALUES VERIFIED] %s\n%!" name)source_transferred_parameter_values_theorems;;
