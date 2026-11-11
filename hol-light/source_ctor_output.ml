(* Expose the exact field normalization and return checks performed for the
   head constructor. The normalized telescope remains the actual stored
   positivity output, without assuming a replacement normalization pass. *)
open Con_leche;;
open Source_syntax;;
open Source_inference;;
open Source_declaration_checks;;
open Source_block_telescope;;
open Source_nest_records;;
open Source_nest_syntax;;
open Source_nest_context;;
open Source_nest_fields;;
let SOURCE_NEST_CTOR_HEAD_OUTPUT = prove
 (`!ctx r env rec prog hi us ds names holes cv nf cs st ks closed outs st'.
   source_nestCtors ctx r env rec prog hi us ds names holes(CONS(cv,nf)cs)st=INR(CONS(ks,closed)outs,st') ==>
   ?crest nds body next.
    source_nestCrest names us ds holes(source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME crest /\
    source_nestFields(rec crest)prog hi nf 0 crest st=INR(ks,(nds,(body,next))) /\
    source_nestResHead body /\
    ALL(\a. ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)hi a)(getAppArgs body) /\
    closed=source_closeTelescope nds hi body`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_NEST_CTORS;SOURCE_BIND_SUCCESS;SOURCE_GUARD_RUN;SOURCE_UNWRAP_RUN;
    LET_DEF;LET_END_DEF;FST;SND;injectivity "sum";PAIR_EQ;injectivity "list"] THEN
  REPEAT STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC[`x':kexpr`;
   `FST(SND(x'''':source_nest_kind list#(kexpr list#(kexpr#source_nest_state))))`;
   `FST(SND(SND(x'''':source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))))`;
   `SND(SND(SND(x'''':source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))))`] THEN
  ASM_REWRITE_TAC[PAIR] THEN ASM_MESON_TAC[PAIR]);;
let source_ctor_output_theorems = ["SOURCE_NEST_CTOR_HEAD_OUTPUT",SOURCE_NEST_CTOR_HEAD_OUTPUT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CTOR OUTPUT VERIFIED] %s\n%!" name)source_ctor_output_theorems;;
