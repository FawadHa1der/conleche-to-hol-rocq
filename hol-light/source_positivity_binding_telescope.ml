(* The local Pi and telescope induction preserve the same canonical stack
   prefix while extending only the concrete field-local variable suffix. *)
open Con_leche;;
open Source_positivity_binding_goal;;
open Source_positivity_binding_steps;;
open Source_positivity_node_structure;;
let SOURCE_POS_BINDING_PI = prove
 (`!S cval env phi r ctx base prog dep kb e A B kind nb ts.
   source_callsSound S cval env phi r /\
   source_call_whnf r env dep e=INR(EForall A B) /\
   source_posBindingJ ctx base
    (SourcePosField prog(SUC dep)(SUC kb)(source_inst1(EFVar dep A)0 B)kind nb)ts ==>
   source_posBindingJ ctx base(SourcePosField prog dep kb e kind(EForall A(source_abstract1 dep 0 nb)))ts`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_POS_BINDING_J] THEN
  X_GEN_TAC `extra:kexpr list` THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_frame dep(EForall A B) /\
    source_knownVariables(APPEND(source_posStackVariables ctx prog base)extra)(EForall A B)`
   STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;
      `APPEND(source_posStackVariables ctx prog base)extra`;`e:kexpr`;`EForall A B`]SOURCE_POS_WHNF_BINDINGS) THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`APPEND(source_posStackVariables ctx prog base)extra`;`A:kexpr`;`B:kexpr`]SOURCE_POS_OPEN_BINDINGS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `source_posBindingJ ctx base
    (SourcePosField prog(SUC dep)(SUC kb)(source_inst1(EFVar dep A)0 B)kind nb)ts` THEN
  REWRITE_TAC[SOURCE_POS_BINDING_J] THEN
  DISCH_THEN(MP_TAC o SPEC `APPEND(extra:kexpr list)[EFVar dep A]`) THEN
  REWRITE_TAC[APPEND_ASSOC] THEN ASM_REWRITE_TAC[LENGTH_APPEND;LENGTH;ADD_CLAUSES] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  UNDISCH_TAC `LENGTH(APPEND(source_posStackVariables ctx prog base)(extra:kexpr list))=dep` THEN
  REWRITE_TAC[LENGTH_APPEND] THEN MESON_TAC[]);;
let SOURCE_POS_BINDING_TELE = prove
 (`!ctx base prog start n j A B kind nd ks nds body ts ts'.
   source_posBindingJ ctx base(SourcePosField prog(start+j)0 A kind nd)ts /\
   source_posBindingJ ctx base
    (SourcePosTele prog start n(SUC j)(source_inst1(EFVar(start+j)A)0 B)ks nds body)ts' ==>
   source_posBindingJ ctx base
    (SourcePosTele prog start(SUC n)j(EForall A B)(CONS kind ks)(CONS nd nds)body)(APPEND ts ts')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_POS_BINDING_J;SOURCE_POS_FOREST_APPEND;ALL_APPEND] THEN
  X_GEN_TAC `extra:kexpr list` THEN STRIP_TAC THEN CONJ_TAC THENL
   [UNDISCH_TAC `source_posBindingJ ctx base(SourcePosField prog(start+j)0 A kind nd)ts` THEN
    REWRITE_TAC[SOURCE_POS_BINDING_J] THEN DISCH_THEN(MP_TAC o SPEC `extra:kexpr list`) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_FRAME_PI_PARTS;SOURCE_KNOWN_CONSTRUCTORS];ALL_TAC] THEN
  MP_TAC(SPECL[`APPEND(source_posStackVariables ctx prog base)extra`;`A:kexpr`;`B:kexpr`]SOURCE_POS_OPEN_BINDINGS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `source_posBindingJ ctx base
    (SourcePosTele prog start n(SUC j)(source_inst1(EFVar(start+j)A)0 B)ks nds body)ts'` THEN
  REWRITE_TAC[SOURCE_POS_BINDING_J] THEN
  DISCH_THEN(MP_TAC o SPEC `APPEND(extra:kexpr list)[EFVar(start+j)A]`) THEN
  REWRITE_TAC[APPEND_ASSOC;ADD_CLAUSES] THEN ASM_REWRITE_TAC[LENGTH_APPEND;LENGTH;ADD_CLAUSES] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  UNDISCH_TAC `LENGTH(APPEND(source_posStackVariables ctx prog base)(extra:kexpr list))=start+j` THEN
  REWRITE_TAC[LENGTH_APPEND] THEN MESON_TAC[]);;
let source_positivity_binding_telescope_theorems=[
 "SOURCE_POS_BINDING_PI",SOURCE_POS_BINDING_PI;
 "SOURCE_POS_BINDING_TELE",SOURCE_POS_BINDING_TELE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY BINDING TELESCOPE VERIFIED] %s\n%!" name)source_positivity_binding_telescope_theorems;;
