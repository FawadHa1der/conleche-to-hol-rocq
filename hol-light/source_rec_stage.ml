(* Complete pure generated-recursion stage. Cached/indexed operations are separate. *)
open Con_leche;;
open Level_compare;;
open Source_syntax;;
open Source_inference;;
open Source_block_shape;;
open Source_block_metadata;;
open Source_block_telescope;;
open Source_nest_records;;
open Source_nest_syntax;;
open Source_nest_context;;
open Source_class_read;;
open Source_class_records;;
open Source_class_generate;;
open Source_target_params;;
open Source_class_fields;;
open Source_class_targets;;
open Source_rec_names;;
open Source_rec_typecheck;;
open Source_rec_rulecheck;;
let SOURCE_LEVEL_NEVER_ZERO = new_recursive_definition level_RECURSION
 `(source_levelNeverZero LZero <=> F) /\ (!p. source_levelNeverZero(LParam p) <=> F) /\
  (!l. source_levelNeverZero(LSucc l) <=> T) /\
  (!a b. source_levelNeverZero(LMax a b) <=> source_levelNeverZero a \/ source_levelNeverZero b) /\
  (!a b. source_levelNeverZero(LIMax a b) <=> source_levelNeverZero b)`;;
let SOURCE_NUM_CTORS_OF = new_recursive_definition list_RECURSION
 `(source_numCtorsOf []=0) /\ (!m ms. source_numCtorsOf(CONS m ms)=LENGTH(source_ms_ctors m)+source_numCtorsOf ms)`;;
let SOURCE_BLOCK_LARGE_ELIM_ALLOWED = new_definition
 `source_blockLargeElimAllowed p nested <=> source_levelNeverZero(source_bs_resSort p) \/
   (source_bs_large p /\ source_blockK p=1 /\ ~nested /\
    (source_numCtorsOf(source_bs_members p)=0 \/ source_numCtorsOf(source_bs_members p)=1))`;;
let SOURCE_STRUCT_ELIM_LEVEL = new_definition
 `source_structElimLevel elim large=if large then LParam elim else LZero`;;
let SOURCE_CLASS_REC_OF = new_definition
 `source_classRecOf recCls cvs t=source_optionMap(\r. cv_name(source_getDefault cvs r(MK_constant_val NAnon [](EBVar 0))))
   (source_find(\r. source_getDefault recCls r 0=t)(list_of_seq I(LENGTH cvs)))`;;
let SOURCE_CLASS_FER = new_definition
 `source_classFeR p ms cvs recCls env=source_consBlockRecsBare p 0
   (MAP(\q. (FST q,source_majorNumIndices(source_getDefault ms(SND q)source_defaultMajor)))(source_zip cvs recCls))env`;;
let SOURCE_GEN_WITH_PREFIX = new_definition
 `source_genWithPrefix g pre=SourceClassGen(source_genNumParams g)(source_genParams g)(source_genClasses g)
   (source_genFormerTys g)(source_genSlots g)(source_genCtors g)(source_genElim g)pre`;;
let SOURCE_GEN_REC_CHECK = new_definition
 `source_genRecCheck r env p nested params tbl rd ms cvs block=
   source_bind(source_targetRecPins p block)(\unused.
   source_bind(source_classStreamRecs r env(source_bs_recs p))(\stream.
   source_bind(source_guard(0<source_blockK p)SourceInvalid SourceNoFormer)(\unused.
   source_bind(source_guard(~(source_bs_large p /\
    ~source_blockLargeElimAllowed p(nested \/ EX(\m. source_majorMember m=NONE)ms)))SourceInvalid SourceLargePropElimination)(\unused.
   let formerTys=MAP cv_type cvs in
   source_bind(source_classesNfs r env p formerTys tbl ms)(\ms1.
   source_bind(source_classesCtors r env p formerTys rd ms1 0 ms1)(\ctors.
   source_bind(source_guard(LENGTH(FILTER source_isMinor(source_readSlots rd))=ITLIST(+) (MAP LENGTH ctors)0)SourceInvalid SourceParameterMismatch)(\unused.
   source_bind(source_resultMapM(source_classFormerTy env cvs)ms1)(\tys.
   let g0=SourceClassGen(source_bs_nP p)params ms1 tys(source_readSlots rd)ctors(source_structElimLevel(source_bs_elim p)(source_bs_large p))[] in
   source_bind(source_unwrap SourceInternal SourceFormerTelescope(source_prefixBinders g0))(\pre.
   let g=source_genWithPrefix g0 pre in
   source_bind(source_classRecTysOk r env g(source_blockK p)(source_bs_recs p)stream(source_readClasses rd))(\gens.
   let envR=source_classFeR p ms1 gens(source_readClasses rd)env in
   source_classRecsRulesOk r env envR g(source_classRecOf(source_readClasses rd)gens)gens(source_readClasses rd)))))))))))`;;
let SOURCE_LEVEL_NEVER_ZERO_SOUND = prove
 (`!l. source_levelNeverZero l ==> !phi. ~(Level_eval phi l=0)`,
  MATCH_MP_TAC level_INDUCT THEN ASM_REWRITE_TAC[SOURCE_LEVEL_NEVER_ZERO;LEVEL_EVAL;NOT_SUC;LEVEL_MAX_ZERO;LEVEL_IMAX_ZERO] THEN MESON_TAC[]);;
let SOURCE_CLASS_FER_TABLES = prove
 (`!p ms cvs cls env. env_tables(source_classFeR p ms cvs cls env)=env_tables env`,
  REWRITE_TAC[SOURCE_CLASS_FER;SOURCE_CONS_BLOCK_RECS_TABLES]);;
let SOURCE_GEN_WITH_PREFIX_FIELDS = prove
 (`!g pre. source_genNumParams(source_genWithPrefix g pre)=source_genNumParams g /\
   source_genParams(source_genWithPrefix g pre)=source_genParams g /\ source_genClasses(source_genWithPrefix g pre)=source_genClasses g /\
   source_genFormerTys(source_genWithPrefix g pre)=source_genFormerTys g /\ source_genSlots(source_genWithPrefix g pre)=source_genSlots g /\
   source_genCtors(source_genWithPrefix g pre)=source_genCtors g /\ source_genElim(source_genWithPrefix g pre)=source_genElim g /\
   source_genPrefix(source_genWithPrefix g pre)=pre`,
  REWRITE_TAC[SOURCE_GEN_WITH_PREFIX;SOURCE_GENNUMPARAMS;SOURCE_GENPARAMS;SOURCE_GENCLASSES;SOURCE_GENFORMERTYS;
   SOURCE_GENSLOTS;SOURCE_GENCTORS;SOURCE_GENELIM;SOURCE_GENPREFIX]);;
let SOURCE_GEN_REC_CHECK_GUARDS = prove
 (`!r env p nested params tbl rd ms cvs block out.
   source_genRecCheck r env p nested params tbl rd ms cvs block=INR out ==>
   source_blockRecLpsOk p /\ source_blockRecNamesUnreserved p /\ source_nameNodup(MAP(\rc. cv_name(source_rs_cvR rc))(source_bs_recs p)) /\
   0<source_blockK p /\ (source_bs_large p ==> source_blockLargeElimAllowed p(nested \/ EX(\m. source_majorMember m=NONE)ms))`,
  REWRITE_TAC[SOURCE_GEN_REC_CHECK;LET_DEF;LET_END_DEF;SOURCE_BIND_SUCCESS;SOURCE_GUARD_RUN] THEN
  REPEAT STRIP_TAC THEN ASM_MESON_TAC[SOURCE_TARGET_REC_PINS_STATIC]);;
let source_rec_stage_theorems = [
 "SOURCE_LEVEL_NEVER_ZERO_SOUND",SOURCE_LEVEL_NEVER_ZERO_SOUND;
 "SOURCE_CLASS_FER_TABLES",SOURCE_CLASS_FER_TABLES;
 "SOURCE_GEN_WITH_PREFIX_FIELDS",SOURCE_GEN_WITH_PREFIX_FIELDS;
 "SOURCE_GEN_REC_CHECK_GUARDS",SOURCE_GEN_REC_CHECK_GUARDS];;
let ()=List.iter(fun(name,th) -> if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE REC STAGE VERIFIED] %s\n%!" name)source_rec_stage_theorems;;
