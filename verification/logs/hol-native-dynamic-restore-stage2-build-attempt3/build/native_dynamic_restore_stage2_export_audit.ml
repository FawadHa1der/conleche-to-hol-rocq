(* The 146 original proof quotations are copied byte-for-byte into ML strings.
   Generated declarations are separately recorded; their kernel count is not guessed. *)
open Hol_fast
let expected_exports = [
  ("Source_refinement_inference.SOURCE_INFER_BODY_REFINES", "!full env left right d e. source_callsRefines env left right ==>\n   source_resultRefines(source_inferBody full left env d e)(source_inferBody full right env d e)");
  ("Source_refinement_inference.SOURCE_INFER_FULL_REFINES", "!env left right d e. source_callsRefines env left right ==>\n   source_resultRefines(source_inferFullBody left env d e)(source_inferFullBody right env d e)");
  ("Source_refinement_inference.SOURCE_INFER_ONLY_REFINES", "!env left right d e. source_callsRefines env left right ==>\n   source_resultRefines(source_inferOnlyBody left env d e)(source_inferOnlyBody right env d e)");
  ("Source_refinement_inference.SOURCE_INFER_IO_BODY_REFINES", "!env left right d e. source_callsRefines env left right ==>\n   source_resultRefines(source_inferOnlyBody(source_ioView left)env d e)\n    (source_inferOnlyBody(source_ioView right)env d e)");
  ("Source_cached_control.SOURCE_CACHED_FLUSH_LEVELS", "!st. source_cachedSimp(source_cachedFlushed st)=source_cachedSimp st /\\\n   source_cachedNonzero(source_cachedFlushed st)=source_cachedNonzero st /\\\n   source_cachedEquiv(source_cachedFlushed st)=source_cachedEquiv st");
  ("Source_cached_control.SOURCE_CACHED_FLUSH_ENV_MEMOS", "!st. source_cachedTypes(source_cachedFlushed st)=(\\k. NONE) /\\\n   source_cachedValues(source_cachedFlushed st)=(\\k. NONE) /\\\n   source_cachedRules(source_cachedFlushed st)=(\\k. NONE) /\\\n   source_cachedActive(source_cachedFlushed st)=source_modeMemosEmpty /\\\n   source_cachedInst(source_cachedFlushed st)=(\\k. NONE) /\\\n   source_cachedEager(source_cachedFlushed st)=source_modeMemosEmpty");
  ("Source_cached_control.SOURCE_CACHED_FLUSH_IDEMPOTENT", "!st. source_cachedFlushed(source_cachedFlushed st)=source_cachedFlushed st");
  ("Source_cached_control.SOURCE_CACHED_EAGER_NESTED", "!st. source_cachedEnterEager T st=(NONE,st) /\\ source_cachedLeaveEager st NONE=st");
  ("Source_cached_control.SOURCE_CACHED_EAGER_ENTER", "!st. FST(source_cachedEnterEager F st)=SOME(source_cachedActive st) /\\\n   source_cachedActive(SND(source_cachedEnterEager F st))=source_cachedEager st /\\\n   source_cachedEager(SND(source_cachedEnterEager F st))=source_modeMemosEmpty");
  ("Source_cached_control.SOURCE_CACHED_EAGER_LEAVE", "!st plain. source_cachedActive(source_cachedLeaveEager st(SOME plain))=plain /\\\n   source_cachedEager(source_cachedLeaveEager st(SOME plain))=source_cachedActive st /\\\n   source_cachedTypes(source_cachedLeaveEager st(SOME plain))=source_cachedTypes st /\\\n   source_cachedInst(source_cachedLeaveEager st(SOME plain))=source_cachedInst st");
  ("Source_cached_control.SOURCE_CACHED_EAGER_ROUNDTRIP", "!st already. source_cachedLeaveEager(SND(source_cachedEnterEager already st))\n    (FST(source_cachedEnterEager already st))=st");
  ("Source_cached_control.SOURCE_CACHED_WITH_EAGER_RUN", "!mode body st value next. source_cachedWithEager mode body st=INR(value,next) <=>\n   ?after. body(SND(source_cachedEnterEager(source_eagerMode mode)st))=INR(value,after) /\\\n    next=source_cachedLeaveEager after(FST(source_cachedEnterEager(source_eagerMode mode)st))");
  ("Source_cached_invariant.SOURCE_CACHED_MODE_EMPTY_OK", "!mode env. source_cachedModeOK mode env source_modeMemosEmpty");
  ("Source_cached_invariant.SOURCE_CACHED_OK_RESIDUE", "!mode env st. source_cachedOK mode env st ==> source_cachedResidue st");
  ("Source_cached_invariant.SOURCE_CACHED_EMPTY_RESIDUE", "source_cachedResidue source_cachedEmpty");
  ("Source_cached_invariant.SOURCE_CACHED_FLUSH_RESIDUE", "!st. source_cachedResidue st ==> source_cachedResidue(source_cachedFlushed st)");
  ("Source_cached_invariant.SOURCE_CACHED_FLUSH_OK", "!mode env st. source_cachedResidue st ==>\n   source_cachedOK mode env(source_cachedFlushed st)");
  ("Source_cached_invariant.SOURCE_CACHED_EMPTY_OK", "!mode env. source_cachedOK mode env source_cachedEmpty");
  ("Source_cached_invariant.SOURCE_CACHED_FLUSH_RUN_OK", "!mode env st value next. source_cachedResidue st /\\\n   source_cachedFlush st=INR(value,next) ==>\n   value=T /\\ next=source_cachedFlushed st /\\ source_cachedOK mode env next");
  ("Source_cached_level_operation.SOURCE_MEMO_INSERT_BACKED", "!P:A->B->bool. !memo key value. source_memoBacked P memo /\\ P key value ==>\n   source_memoBacked P(source_memoInsert key value memo)");
  ("Source_cached_level_operation.SOURCE_MEMO_EMPTY_BACKED", "!P:A->B->bool. source_memoBacked P(\\key. NONE)");
  ("Source_cached_level_operation.SOURCE_CACHED_SIMPLIFY_MAP_CORRECT", "!u memo. source_memoBacked(\\key value. value=uc_simplify key)memo ==>\n   FST(source_cachedSimplifyMap u memo)=uc_simplify u /\\\n   source_memoBacked(\\key value. value=uc_simplify key)(SND(source_cachedSimplifyMap u memo))");
  ("Source_cached_level_operation.SOURCE_CACHED_EQUIV_RESULT_CORRECT", "!l r. ~(l=r) ==>\n   source_cachedEquivResult l r(uc_simplify l)(uc_simplify r)=uc_equiv l r");
  ("Source_cached_level_operation.SOURCE_CACHED_LEVEL_UPDATE_OK", "!mode env st simp eqv. source_cachedOK mode env st /\\\n   source_memoBacked(\\u v. v=uc_simplify u)simp /\\\n   source_memoBacked(\\p b. uc_equiv(FST p)(SND p)=SOME b)eqv ==>\n   source_cachedOK mode env(source_cachedLevelUpdate simp eqv st)");
  ("Source_cached_level_operation.SOURCE_CACHED_EQUIV_M_CORRECT", "!mode env l r st answer next. source_cachedOK mode env st /\\\n   source_cachedEquivM l r st=INR(answer,next) ==>\n   answer=uc_equiv l r /\\ source_cachedOK mode env next");
  ("Source_inference_frame_atoms.SOURCE_FRAME_RESULT_CASES", "(!d err. source_frameResult d(INL err)) /\\\n   (!d v. source_frameResult d(INR v) <=> source_frame d v) /\\\n   (!d k reason. source_frameResult d(source_fail k reason))");
  ("Source_inference_frame_atoms.SOURCE_FRAME_RESULT_BIND", "!d. !x:source_error+A. !k:A->source_error+kexpr.\n   source_frameResult d(source_bind x k) <=> !a. x=INR a ==> source_frameResult d(k a)");
  ("Source_inference_frame_atoms.SOURCE_FRAME_RESULT_INFER", "!env r d e. source_callsFrames env r /\\ source_frame d e ==>\n   source_frameResult d(source_call_infer r env d e)");
  ("Source_inference_frame_atoms.SOURCE_FRAME_RESULT_WHNF", "!env r d e. source_callsFrames env r /\\ source_frame d e ==>\n   source_frameResult d(source_call_whnf r env d e)");
  ("Source_inference_frame_atoms.SOURCE_STORED_TYPE_FRAME", "!env c ci d us. source_envScoped env /\\ Env_find env c=SOME ci ==>\n   source_frame d(source_instantiateLevels(cv_lparams(toConstantVal ci))us(cv_type(toConstantVal ci)))");
  ("Source_inference_frame_atoms.SOURCE_INFER_VARIABLE_FRAME", "!env r full d i ty. source_frame d(EFVar i ty) ==>\n   source_frameResult d(source_inferBody full r env d(EFVar i ty))");
  ("Source_inference_frame_atoms.SOURCE_INFER_CONSTANT_FRAME", "!env r full d c us. source_envScoped env ==>\n   source_frameResult d(source_inferBody full r env d(EConst c us))");
  ("Source_inference_frame_atoms.SOURCE_INFER_LITERAL_FRAME", "!env r full d lit. source_frameResult d(source_inferBody full r env d(ELit lit))");
  ("Source_inference_frame_atoms.SOURCE_INFER_ATOMIC_FRAME", "(!env r full d i. source_frameResult d(source_inferBody full r env d(EBVar i))) /\\\n   (!env r full d u. source_frameResult d(source_inferBody full r env d(ESort u)))");
  ("Source_inference_frame_compound.SOURCE_APP_RESULT_FRAME", "!env r full d a w. source_frame d a /\\ source_frame d w ==>\n   source_frameResult d\n    (match w with EForall ty b -> source_bind\n     (if full then source_bind(source_call_infer r env d a)(\\ta.\n       source_bind(source_defeqArg r env d a ta ty)(\\eq. source_guard eq SourceInvalid SourceParameterMismatch)) else INR T)\n     (\\ignored. INR(source_inst1 a 0 b))\n    | _ -> source_fail SourceInvalid SourceFormerTelescope)");
  ("Source_inference_frame_compound.SOURCE_INFER_APPLICATION_FRAME", "!env r full d f a. source_callsFrames env r /\\ source_frame d(EApp f a) ==>\n   source_frameResult d(source_inferBody full r env d(EApp f a))");
  ("Source_inference_frame_compound.SOURCE_INFER_LAMBDA_FRAME", "!env r full d A body. source_callsFrames env r /\\ source_frame d(ELam A body) ==>\n   source_frameResult d(source_inferBody full r env d(ELam A body))");
  ("Source_inference_frame_compound.SOURCE_INFER_PI_FRAME", "!env r full d A body. source_frameResult d(source_inferBody full r env d(EForall A body))");
  ("Source_inference_frame_compound.SOURCE_INFER_LET_FRAME", "!env r full d A v body. source_callsFrames env r /\\ source_frame d(ELet A v body) ==>\n   source_frameResult d(source_inferBody full r env d(ELet A v body))");
  ("Source_inference_frame_compound.SOURCE_INFER_PROJECTION_FRAME", "!env r full d sn i e. source_callsFrames env r /\\ source_projectionScoped env /\\ source_frame d(EProj sn i e) ==>\n   source_frameResult d(source_inferBody full r env d(EProj sn i e))");
  ("Source_inference_frames.SOURCE_INFER_BODY_FRAME_RESULT", "!env r full d e. source_callsFrames env r /\\ source_envScoped env /\\ source_projectionScoped env /\\ source_frame d e ==>\n   source_frameResult d(source_inferBody full r env d e)");
  ("Source_inference_frames.SOURCE_INFER_BODY_FRAME", "!env r full d e ty. source_callsFrames env r /\\ source_envScoped env /\\ source_projectionScoped env /\\\n   source_frame d e /\\ source_inferBody full r env d e=INR ty ==> source_frame d ty");
  ("Source_inference_frames.SOURCE_INFER_FULL_FRAMES", "!env r. source_callsFrames env r /\\ source_envScoped env /\\ source_projectionScoped env ==>\n   source_unaryFrames(source_inferFullBody r env)");
  ("Source_inference_frames.SOURCE_INFER_ONLY_FRAMES", "!env r. source_callsFrames env r /\\ source_envScoped env /\\ source_projectionScoped env ==>\n   source_unaryFrames(source_inferOnlyBody(source_ioView r)env)");
  ("Source_normal_frames.SOURCE_NATIVE_OUTPUT_CLOSED", "!r env d e out. source_reduceNat r env d e=INR(SOME out) ==>\n   source_fvarRange out=0 /\\ source_bvarBound out=0");
  ("Source_normal_frames.SOURCE_NATIVE_OUTPUT_FRAME", "!r env d e out. source_reduceNat r env d e=INR(SOME out) ==> source_frame d out");
  ("Source_normal_frames.SOURCE_DELTA_OUTPUT_FRAME", "!env d e out. source_envScoped env /\\ source_frame d e /\\ source_unfoldDefinition env e=SOME out ==>\n   source_frame d out");
  ("Source_normal_loop_frames.SOURCE_WHNF_STEP_FRAME", "!r env d k e. source_callsFrames env r /\\ source_envScoped env /\\ source_frame d e /\\\n   (!v. source_frame d v ==> source_frameResult d(k v)) ==>\n   source_frameResult d(source_whnfStep r env d k e)");
  ("Source_normal_loop_frames.SOURCE_WHNF_LOOP_FRAME_RESULT", "!n r env d e. source_callsFrames env r /\\ source_envScoped env /\\ source_frame d e ==>\n   source_frameResult d(source_whnfLoop r env d n e)");
  ("Source_normal_loop_frames.SOURCE_WHNF_BODY_FRAMES", "!env r. source_callsFrames env r /\\ source_envScoped env ==> source_unaryFrames(source_whnfBody r env)");
  ("Source_shift_bulk.SOURCE_TAKE_MAP", "!xs:A list. !f:A->B. !n. source_take n(MAP f xs)=MAP f(source_take n xs)");
  ("Source_shift_bulk.SOURCE_DEPTH_NTH", "!xs n p. source_nth n(MAP(source_depthShift p)xs)=source_depthShift p(source_nth n xs)");
  ("Source_shift_bulk.SOURCE_DEPTH_INST_WALK", "!e p count f g d. (!k n. g k n=source_depthShift p(f k n)) ==>\n   source_instWalk g count(source_depthShift p e)d=source_depthShift p(source_instWalk f count e d)");
  ("Source_shift_bulk.SOURCE_DEPTH_INST_BOUNDED", "!fuel p vs e d. source_instBounded fuel(MAP(source_depthShift p)vs)(source_depthShift p e)d=\n   source_depthShift p(source_instBounded fuel vs e d)");
  ("Source_shift_bulk.SOURCE_DEPTH_INSTANTIATE_LIST", "!p vs e d. source_instantiateList(MAP(source_depthShift p)vs)(source_depthShift p e)d=\n   source_depthShift p(source_instantiateList vs e d)");
  ("Source_shift_eager.SOURCE_EAGER_SHAPE", "!e. source_isEagerReduce e <=> ?us ty a. e=EApp(EApp(EConst source_eagerReduceName us)ty)a");
  ("Source_shift_eager.SOURCE_DEPTH_IS_EAGER", "!p e. source_isEagerReduce(source_depthShift p e) <=> source_isEagerReduce e");
  ("Source_shift_eager.SOURCE_DEPTH_DEFEQ_ARG", "!env r p d a ta ty. source_callsShift env r /\\ p<=d /\\ source_frame d ta /\\ source_frame d ty ==>\n   source_defeqArg r env(SUC d)(source_depthShift p a)(source_depthShift p ta)(source_depthShift p ty)=\n    source_defeqArg r env d a ta ty");
  ("Source_shift_leaves.SOURCE_DEPTH_LEAF_SELF", "!p i ty. i<p ==> source_depthLeaf p(i,ty)=(i,ty)");
  ("Source_shift_leaves.SOURCE_DEPTH_LEAVES_SELF", "!e p. source_wscoped p e ==> MAP(source_depthLeaf p)(source_fvarLeaves e)=source_fvarLeaves e");
  ("Source_shift_leaves.SOURCE_DEPTH_SHIFT_LEAVES", "!e p d. source_wscoped d e ==>\n   source_fvarLeaves(source_depthShift p e)=MAP(source_depthLeaf p)(source_fvarLeaves e)");
  ("Source_shift_leaves.SOURCE_DEPTH_SHIFT_LEVELS", "!e p ks us. source_depthShift p(source_instantiateLevels ks us e)=\n   source_instantiateLevels ks us(source_depthShift p e)");
  ("Source_shift_leaves.SOURCE_DEPTH_SHIFT_HAS_FVAR", "!e p. source_hasFvar(source_depthShift p e) <=> source_hasFvar e");
  ("Source_shift_leaves.SOURCE_DEPTH_SHIFT_CLOSED", "!e p. ~source_hasFvar e ==> source_depthShift p e=e");
  ("Source_shift_infer_guards.SOURCE_DEPTH_OPENING", "!p d body ty. p<=d ==> source_depthShift p(source_inst1(EFVar d ty)0 body)=\n   source_inst1(EFVar(SUC d)(source_depthShift p ty))0(source_depthShift p body)");
  ("Source_shift_infer_guards.SOURCE_DEPTH_ENSURE_SORT", "!env r p d e. source_callsShift env r /\\ p<=d /\\ source_frame d e ==>\n   source_ensureSort r env(SUC d)(source_depthShift p e)=source_ensureSort r env d e");
  ("Source_shift_infer_guards.SOURCE_DEPTH_TYPE_AT", "!entry us args pe p. source_fvarRange(source_pe_body entry)=0 ==>\n   source_typeAt entry us(MAP(source_depthShift p)args)(source_depthShift p pe)=\n    source_depthShift p(source_typeAt entry us args pe)");
  ("Source_shift_infer_guards.SOURCE_DEPTH_INFER_PROJECTION", "!env sn i pe te p. source_projectionScoped env ==>\n   source_inferProjection env sn i(source_depthShift p pe)(source_depthShift p te)=\n    source_depthMap(source_depthShift p)(source_inferProjection env sn i pe te)");
  ("Source_shift_infer_checks.SOURCE_DEPTH_INFER_SORT", "!env r p d A. source_callsShift env r /\\ source_callsFrames env r /\\ p<=d /\\ source_frame d A ==>\n   source_bind(source_call_infer r env(SUC d)(source_depthShift p A))(source_ensureSort r env(SUC d))=\n   source_bind(source_call_infer r env d A)(source_ensureSort r env d)");
  ("Source_shift_infer_checks.SOURCE_DEPTH_DOMAIN_CHECK", "!env r p d A. source_callsShift env r /\\ source_callsFrames env r /\\ p<=d /\\ source_frame d A ==>\n   source_bind(source_call_infer r env(SUC d)(source_depthShift p A))(\\ty.\n    source_bind(source_ensureSort r env(SUC d)ty)(\\ignored. INR T))=\n   source_bind(source_call_infer r env d A)(\\ty.\n    source_bind(source_ensureSort r env d ty)(\\ignored. INR T))");
  ("Source_shift_infer_checks.SOURCE_DEPTH_ARGUMENT_CHECK", "!env r p d a ty. source_callsShift env r /\\ source_callsFrames env r /\\ p<=d /\\ source_frame d a /\\ source_frame d ty ==>\n   source_bind(source_call_infer r env(SUC d)(source_depthShift p a))(\\ta.\n    source_bind(source_defeqArg r env(SUC d)(source_depthShift p a)ta(source_depthShift p ty))\n     (\\eq. source_guard eq SourceInvalid SourceParameterMismatch))=\n   source_bind(source_call_infer r env d a)(\\ta.\n    source_bind(source_defeqArg r env d a ta ty)(\\eq. source_guard eq SourceInvalid SourceParameterMismatch))");
  ("Source_shift_infer_checks.SOURCE_DEPTH_LET_CHECK", "!env r p d ty v. source_callsShift env r /\\ source_callsFrames env r /\\ p<=d /\\ source_frame d ty /\\ source_frame d v ==>\n   source_bind(source_call_infer r env(SUC d)(source_depthShift p ty))(\\tt.\n    source_bind(source_ensureSort r env(SUC d)tt)(\\ignored.\n     source_bind(source_call_infer r env(SUC d)(source_depthShift p v))(\\tv.\n      source_bind(source_call_defeq r env(SUC d)tv(source_depthShift p ty))\n       (\\eq. source_guard eq SourceInvalid SourceParameterMismatch))))=\n   source_bind(source_call_infer r env d ty)(\\tt.\n    source_bind(source_ensureSort r env d tt)(\\ignored.\n     source_bind(source_call_infer r env d v)(\\tv.\n      source_bind(source_call_defeq r env d tv ty)(\\eq. source_guard eq SourceInvalid SourceParameterMismatch))))");
  ("Source_shift_application.SOURCE_DEPTH_BIND_UNCHANGED", "!g:A->B. !x:source_error+C. !k:C->source_error+A. !k':C->source_error+B.\n   (!a. x=INR a ==> k' a=source_depthMap g(k a)) ==>\n   source_bind x k'=source_depthMap g(source_bind x k)");
  ("Source_shift_application.SOURCE_DEPTH_APP_RESULT", "!env r full p d a w. source_callsShift env r /\\ source_callsFrames env r /\\ p<=d /\\ source_frame d a /\\ source_frame d w ==>\n   (match source_depthShift p w with EForall ty b -> source_bind\n     (if full then source_bind(source_call_infer r env(SUC d)(source_depthShift p a))(\\ta.\n       source_bind(source_defeqArg r env(SUC d)(source_depthShift p a)ta ty)\n         (\\eq. source_guard eq SourceInvalid SourceParameterMismatch)) else INR T)\n     (\\ignored. INR(source_inst1(source_depthShift p a)0 b))\n    | _ -> source_fail SourceInvalid SourceFormerTelescope)=\n   source_depthMap(source_depthShift p)\n    (match w with EForall ty b -> source_bind\n     (if full then source_bind(source_call_infer r env d a)(\\ta.\n       source_bind(source_defeqArg r env d a ta ty)(\\eq. source_guard eq SourceInvalid SourceParameterMismatch)) else INR T)\n     (\\ignored. INR(source_inst1 a 0 b))\n    | _ -> source_fail SourceInvalid SourceFormerTelescope)");
  ("Source_shift_application.SOURCE_DEPTH_INFER_APPLICATION", "!env r full p d f a. source_callsShift env r /\\ source_callsFrames env r /\\ p<=d /\\ source_frame d(EApp f a) ==>\n   source_inferBody full r env(SUC d)(source_depthShift p(EApp f a))=\n    source_depthMap(source_depthShift p)(source_inferBody full r env d(EApp f a))");
  ("Source_shift_reduction.SOURCE_DEPTH_INST_SPINE", "!xs p t e. source_depthShift p(source_instSpine xs t e)=\n   source_instSpine(MAP(source_depthShift p)xs)t(source_depthShift p e)");
  ("Source_shift_reduction.SOURCE_DEPTH_PI_RESIDUAL", "!xs ty p. source_piResidual(MAP(source_depthShift p)xs)(source_depthShift p ty)=\n   source_optionMap(source_depthShift p)(source_piResidual xs ty)");
  ("Source_shift_reduction.SOURCE_DEPTH_HEAD_HINT", "!env e p. source_headHint env(source_depthShift p e)=source_headHint env e");
  ("Source_shift_reduction.SOURCE_DEPTH_UNFOLDABLE", "!env e p. source_unfoldableHead env(source_depthShift p e) <=> source_unfoldableHead env e");
  ("Source_shift_reduction.SOURCE_DEPTH_CTOR_APP", "!env e p. source_isCtorApp env(source_depthShift p e) <=> source_isCtorApp env e");
  ("Source_shift_reduction.SOURCE_DEPTH_UNFOLD_INFO", "!ci us args p. source_constantScoped ci ==>\n   source_unfoldInfo ci us(MAP(source_depthShift p)args)=source_optionMap(source_depthShift p)(source_unfoldInfo ci us args)");
  ("Source_shift_reduction.SOURCE_DEPTH_UNFOLD_FOUND", "!env c us args p. source_envScoped env ==>\n   source_unfoldFound(Env_find env c)us(MAP(source_depthShift p)args)=\n    source_optionMap(source_depthShift p)(source_unfoldFound(Env_find env c)us args)");
  ("Source_shift_reduction.SOURCE_DEPTH_UNFOLD_DEFINITION", "!env e p. source_envScoped env ==>\n   source_unfoldDefinition env(source_depthShift p e)=source_optionMap(source_depthShift p)(source_unfoldDefinition env e)");
  ("Source_hoist_walk.SOURCE_H_MARK_LENGTH", "!target k i. LENGTH(source_hMark target k i)=LENGTH target");
  ("Source_hoist_walk.SOURCE_H_MARK_DECREASES", "!target k i. k<LENGTH target /\\ source_hPending i(source_hAt target k) ==>\n   SUC(source_hRemaining i(source_hMark target k i))=source_hRemaining i target");
  ("Source_hoist_walk.SOURCE_H_RUN_LENGTH", "!i edges target stack final. source_hRun i edges target stack final ==> LENGTH final=LENGTH target");
  ("Source_hoist_walk.SOURCE_H_RUN_DETERMINISTIC", "!i edges target stack final. source_hRun i edges target stack final ==>\n   !other. source_hRun i edges target stack other ==> final=other");
  ("Source_hoist_measure.SOURCE_H_BUDGET_ARITH", "!a degree e r. e<=degree ==> SUC(a+e+r)<=(a+SUC degree)+SUC r");
  ("Source_hoist_measure.SOURCE_H_SKIP_MEASURE", "!i degree target k rest. source_hMeasure i degree target rest<source_hMeasure i degree target(CONS k rest)");
  ("Source_hoist_measure.SOURCE_H_VISIT_MEASURE", "!i degree target k (rest:num list) (edges:num->num list). k<LENGTH target /\\ source_hPending i(source_hAt target k) /\\ LENGTH(edges k)<=degree ==>\n   source_hMeasure i degree(source_hMark target k i)(APPEND(REVERSE(edges k))rest)<source_hMeasure i degree target(CONS k rest)");
  ("Source_hoist_adequacy.SOURCE_ALL_REVERSE", "!xs P. ALL P(REVERSE(xs:A list)) <=> ALL P xs");
  ("Source_hoist_adequacy.SOURCE_H_SMALLER_BUDGET", "!a b f. a<b /\\ b<=SUC f ==> a<=f");
  ("Source_hoist_adequacy.SOURCE_H_ADEQUATE", "!fuel i edges degree size target stack.\n   (!k. k<size ==> ALL(\\n. n<size)(edges k) /\\ LENGTH(edges k)<=degree) /\\\n   LENGTH target=size /\\ ALL(\\n. n<size)stack /\\ source_hMeasure i degree target stack<=fuel ==>\n   source_hRun i edges target stack(source_hWalkFuel fuel i edges target stack)");
  ("Source_hoist_adequacy.SOURCE_H_COMPLETE", "!i edges degree size target stack.\n   (!k. k<size ==> ALL(\\n. n<size)(edges k) /\\ LENGTH(edges k)<=degree) /\\\n   LENGTH target=size /\\ ALL(\\n. n<size)stack ==>\n   source_hRun i edges target stack(source_hWalk i degree edges target stack)");
  ("Source_shift_spine.SOURCE_DEPTH_DEFEQ_LIST", "!xs env r p d ys. source_callsShift env r /\\ p<=d /\\ ALL(source_frame d)xs /\\ ALL(source_frame d)ys ==>\n   source_defEqList r env(SUC d)(MAP(source_depthShift p)xs)(MAP(source_depthShift p)ys)=\n   source_defEqList r env d xs ys");
  ("Source_shift_spine.SOURCE_DEPTH_DEFEQ_SPINE", "!env r p d a b. source_callsShift env r /\\ p<=d /\\ source_frame d a /\\ source_frame d b ==>\n   source_defeqSpine r env(SUC d)(source_depthShift p a)(source_depthShift p b)=source_defeqSpine r env d a b");
  ("Source_shift_iota_lists.SOURCE_PI_RESIDUAL_FRAME", "!xs ty d out. source_frame d ty /\\ ALL(source_frame d)xs /\\ source_piResidual xs ty=SOME out ==> source_frame d out");
  ("Source_shift_iota_lists.SOURCE_DEPTH_IOTA_CERTIFICATES", "!xs env r p d ty. source_callsShift env r /\\ source_callsFrames env r /\\ p<=d /\\\n   source_frame d ty /\\ ALL(source_frame d)xs ==>\n   source_iotaCertsFull(MAP(source_depthShift p)xs)r env(SUC d)(source_depthShift p ty)=source_iotaCertsFull xs r env d ty");
  ("Source_shift_iota_lists.SOURCE_DEPTH_IOTA_INDICES", "!env r p d mI rP cnP ty xs idx. source_callsShift env r /\\ p<=d /\\ source_frame d ty /\\\n   ALL(source_frame d)xs /\\ ALL(source_frame d)idx ==>\n   source_iotaIndexOk r env(SUC d)mI rP cnP(source_depthShift p ty)(MAP(source_depthShift p)xs)(MAP(source_depthShift p)idx)=\n   source_iotaIndexOk r env d mI rP cnP ty xs idx");
  ("Source_shift_iota_lists.SOURCE_DEPTH_FIRE_COMPARANDS", "!rl lps us ctorLps xs rP p.\n   (!ls pins. rr_fire rl=FireNested ls pins ==> ALL(\\pin. source_fvarRange pin=0)pins) ==>\n   source_recFireComparands rl lps us ctorLps(MAP(source_depthShift p)xs)rP=\n    (FST(source_recFireComparands rl lps us ctorLps xs rP),\n     MAP(source_depthShift p)(SND(source_recFireComparands rl lps us ctorLps xs rP)))");
  ("Source_shift_fire_check.SOURCE_STORED_NESTED_PINS_CLOSED", "!env c cv mI rP rules rl ls pins. source_rulesScoped env /\\\n   Env_find env c=SOME(CIRec cv mI rP rules) /\\ MEM rl rules /\\ rr_fire rl=FireNested ls pins ==>\n   ALL(\\pin. source_fvarRange pin=0)pins");
  ("Source_shift_fire_check.SOURCE_STORED_TYPE_SHIFT", "!env c ci p us. source_envScoped env /\\ Env_find env c=SOME ci ==>\n   source_depthShift p(source_instantiateLevels(cv_lparams(toConstantVal ci))us(cv_type(toConstantVal ci)))=\n   source_instantiateLevels(cv_lparams(toConstantVal ci))us(cv_type(toConstantVal ci))");
  ("Source_shift_fire_check.SOURCE_DEPTH_FIRE_CHECK", "!env r mode c cv mI rP rules cj cvj np nf rl us usj xs ms p d.\n   source_callsShift env r /\\ source_callsFrames env r /\\ source_envScoped env /\\ source_rulesScoped env /\\\n   Env_find env c=SOME(CIRec cv mI rP rules) /\\ Env_find env cj=SOME(CICtor cvj np nf) /\\ MEM rl rules /\\\n   LENGTH xs=mI+1 /\\ p<=d /\\ ALL(source_frame d)xs /\\ ALL(source_frame d)ms ==>\n   source_fireCheck mode r env(SUC d)cv mI rP rl cvj us usj(MAP(source_depthShift p)xs)(MAP(source_depthShift p)ms)=\n   source_fireCheck mode r env d cv mI rP rl cvj us usj xs ms");
  ("Source_shift_iota_prepared.SOURCE_STORED_RHS_FRAME", "!env c cv mI rP rules rl us d. source_ruleRhsScoped env /\\\n   Env_find env c=SOME(CIRec cv mI rP rules) /\\ MEM rl rules ==>\n   source_frame d(source_instantiateLevels(cv_lparams cv)us(rr_rhs rl))");
  ("Source_shift_iota_prepared.SOURCE_STORED_RHS_SHIFT", "!env c cv mI rP rules rl us p. source_ruleRhsScoped env /\\\n   Env_find env c=SOME(CIRec cv mI rP rules) /\\ MEM rl rules ==>\n   source_depthShift p(source_instantiateLevels(cv_lparams cv)us(rr_rhs rl))=\n   source_instantiateLevels(cv_lparams cv)us(rr_rhs rl)");
  ("Source_shift_iota_prepared.SOURCE_IOTA_PREPARED_FRAME", "!env r mode c cv mI rP rules us xs major d v.\n   source_ruleRhsScoped env /\\ Env_find env c=SOME(CIRec cv mI rP rules) /\\\n   ALL(source_frame d)xs /\\ source_frame d major /\\\n   source_iotaPrepared mode r env d cv mI rP rules us xs major=INR(SOME v) ==> source_frame d v");
  ("Source_shift_iota_prepared.SOURCE_DEPTH_IOTA_PREPARED", "!env r mode c cv mI rP rules us xs major p d.\n   source_callsShift env r /\\ source_callsFrames env r /\\ source_envScoped env /\\ source_rulesScoped env /\\ source_ruleRhsScoped env /\\\n   Env_find env c=SOME(CIRec cv mI rP rules) /\\ LENGTH xs=mI+1 /\\ p<=d /\\\n   ALL(source_frame d)xs /\\ source_frame d major ==>\n   source_iotaPrepared mode r env(SUC d)cv mI rP rules us(MAP(source_depthShift p)xs)(source_depthShift p major)=\n   source_depthMap(source_optionMap(source_depthShift p))(source_iotaPrepared mode r env d cv mI rP rules us xs major)");
  ("Source_major_branches.SOURCE_MAJOR_CONVERSION_REFERENCE", "!mode r env d recName rules major.\n   source_majorConversion mode r env d recName rules major=source_majorToCtor mode r env d recName rules major");
  ("Source_shift_guards.SOURCE_DEPTH_LEAF_EXPR", "!p l. EFVar(FST(source_depthLeaf p l))(SND(source_depthLeaf p l))=\n   source_depthShift p(EFVar(FST l)(SND l))");
  ("Source_shift_guards.SOURCE_DEPTH_LEAF_INJECTIVE", "!p a b. source_depthLeaf p a=source_depthLeaf p b <=> a=b");
  ("Source_shift_guards.SOURCE_DEPTH_LEAF_MEM", "!p l xs. MEM(source_depthLeaf p l)(MAP(source_depthLeaf p)xs) <=> MEM l xs");
  ("Source_shift_guards.SOURCE_DEPTH_SCOPE_ALLOWED", "!d p fab major. p<=d /\\ source_wscoped d fab /\\ source_wscoped d major ==>\n   (source_scopeAllowed(SUC d)(source_depthShift p fab)(source_depthShift p major) <=>\n    source_scopeAllowed d fab major)");
  ("Source_shift_reader_wrappers.SOURCE_DEPTH_RESIDUAL", "!e p. source_residualPW(source_optionMap(source_depthShift p)e)=source_residualPW e");
  ("Source_shift_reader_wrappers.SOURCE_DEPTH_LAM_PROJ", "!e p k. source_lamProj k(source_depthShift p e)=source_lamProj k e");
  ("Source_shift_reader_wrappers.SOURCE_DEPTH_NUM_ARGS", "!e p. source_numArgs(source_depthShift p e)=source_numArgs e");
  ("Source_shift_reader_wrappers.SOURCE_DEPTH_BINDER_DOM", "!k e p. source_binderDom k(source_depthShift p e)=source_optionMap(source_depthShift p)(source_binderDom k e)");
  ("Source_shift_reader_wrappers.SOURCE_DEPTH_UNWRAP", "!fuel env e p. source_unwrapIdDefs env fuel(source_depthShift p e)=source_depthShift p(source_unwrapIdDefs env fuel e)");
  ("Source_shift_reader_wrappers.SOURCE_DEPTH_PEEL_WRAPPERS", "!k env e p. source_peelPisW env k(source_depthShift p e)=source_optionMap(source_depthShift p)(source_peelPisW env k e)");
  ("Source_shift_reader_wrappers.SOURCE_DEPTH_RESIDUAL_PEEL", "!env n e p. source_residualPW(source_peelPisW env n(source_depthShift p e))=\n   source_residualPW(source_peelPisW env n e)");
  ("Source_shift_prop_reader.SOURCE_DEPTH_HEAD_TYPE_PW", "!env root d e n p. source_headTypePW env(source_depthShift p root)d(source_depthShift p e)n=\n   source_headTypePW env root d e n");
  ("Source_shift_prop_reader.SOURCE_DEPTH_TYPE_SORT_FVAR", "!env root d i ty p. source_typeSortPWGo env(source_depthShift p root)d(source_depthShift p(EFVar i ty))=\n   source_typeSortPWGo env root d(EFVar i ty)");
  ("Source_shift_prop_reader.SOURCE_DEPTH_TYPE_SORT_BVAR", "!env root d i p. source_typeSortPWGo env(source_depthShift p root)d(source_depthShift p(EBVar i))=\n   source_typeSortPWGo env root d(EBVar i)");
  ("Source_shift_prop_reader.SOURCE_DEPTH_TYPE_SORT_GO", "!e env root d p. source_typeSortPWGo env(source_depthShift p root)d(source_depthShift p e)=source_typeSortPWGo env root d e");
  ("Source_shift_prop_reader.SOURCE_DEPTH_TYPE_SORT_PW", "!env e p. source_typeSortPW env(source_depthShift p e)=source_typeSortPW env e");
  ("Source_shift_prop_reader.SOURCE_DEPTH_HEAD_PROOF_PW", "!env e p. source_headProofPW env(source_depthShift p e)=source_headProofPW env e");
  ("Source_shift_prop_reader.SOURCE_DEPTH_PROOF_PW", "!e env p. source_proofPW env(source_depthShift p e)=source_proofPW env e");
  ("Source_shift_prop_reader.SOURCE_DEPTH_FAST_PROOF_QUERIES", "!env e p. (source_notProofFast env(source_depthShift p e) <=> source_notProofFast env e) /\\\n   (source_isProofFast env(source_depthShift p e) <=> source_isProofFast env e)");
  ("Source_shift_proof_irrel.SOURCE_DEPTH_PROOF_IRREL_RIGHT", "!env r p d b okA. source_callsShift env r /\\ source_callsFrames env r /\\ p<=d /\\ source_frame d b ==>\n   source_proofIrrelRight r env(SUC d)(source_depthShift p b)okA=source_proofIrrelRight r env d b okA");
  ("Source_shift_proof_irrel.SOURCE_DEPTH_PROOF_IRREL", "!env r p d a b. source_callsShift env r /\\ source_callsFrames env r /\\ p<=d /\\ source_frame d a /\\ source_frame d b ==>\n   source_proofIrrel r env(SUC d)(source_depthShift p a)(source_depthShift p b)=source_proofIrrel r env d a b");
  ("Source_shift_proof_irrel.SOURCE_DEPTH_PROP_IRREL", "!env r p d a b. source_callsShift env r /\\ source_callsFrames env r /\\ p<=d /\\ source_frame d a /\\ source_frame d b ==>\n   source_propIrrel r env(SUC d)(source_depthShift p a)(source_depthShift p b)=source_propIrrel r env d a b");
  ("Source_shift_fabrication.SOURCE_CHECKED_FABRICATION_FRAME", "!mode r env d tm major fab v. source_frame d major /\\\n   source_checkedFabrication mode r env d tm major fab=INR v ==> source_frame d v");
  ("Source_shift_fabrication.SOURCE_DEPTH_CHECKED_FABRICATION", "!env r mode p d tm major fab. source_callsShift env r /\\ source_callsFrames env r /\\ p<=d /\\\n   source_frame d tm /\\ source_frame d major /\\ source_frame d fab ==>\n   source_checkedFabrication mode r env(SUC d)(source_depthShift p tm)(source_depthShift p major)(source_depthShift p fab)=\n   source_depthMap(source_depthShift p)(source_checkedFabrication mode r env d tm major fab)");
  ("Source_shift_structure.SOURCE_DEPTH_NEUTRAL", "!e p. source_neutral(source_depthShift p e) <=> source_neutral e");
  ("Source_shift_structure.SOURCE_DEPTH_ETA_CTOR_SHAPE", "!env e p. source_etaCtorShape env(source_depthShift p e) <=> source_etaCtorShape env e");
  ("Source_shift_structure.SOURCE_DEPTH_PROJECTIONS", "!sn b xs p. MAP(\\j. EProj sn j(source_depthShift p b))xs=\n   MAP(source_depthShift p)(MAP(\\j. EProj sn j b)xs)");
  ("Source_shift_structure.SOURCE_PROJECTIONS_FRAME", "!d sn b xs. source_frame d b ==> ALL(source_frame d)(MAP(\\j. EProj sn j b)xs)");
  ("Source_shift_structure.SOURCE_DEPTH_STRUCT_ETA_WITH", "!env r p d a b w. source_callsShift env r /\\ p<=d /\\ source_frame d a /\\ source_frame d b /\\ source_frame d w ==>\n   source_structEtaCertWith r env(SUC d)(source_depthShift p a)(source_depthShift p b)(source_depthShift p w)=\n   source_structEtaCertWith r env d a b w");
  ("Source_shift_structure.SOURCE_DEPTH_STRUCT_ETA", "!env r p d a b. source_callsShift env r /\\ source_callsFrames env r /\\ p<=d /\\ source_frame d a /\\ source_frame d b ==>\n   source_structEtaCert r env(SUC d)(source_depthShift p a)(source_depthShift p b)=source_structEtaCert r env d a b");
  ("Source_shift_major_branches.SOURCE_DEPTH_CONST_APPLICATION", "!p c us xs. mkAppN(EConst c us)(MAP(source_depthShift p)xs)=source_depthShift p(mkAppN(EConst c us)xs)");
  ("Source_shift_major_branches.SOURCE_CONST_APPLICATION_FRAME", "!d c us xs. ALL(source_frame d)xs ==> source_frame d(mkAppN(EConst c us)xs)");
  ("Source_shift_major_branches.SOURCE_DEPTH_ETA_FAB_ARGS", "!tn xs major nf p. source_etaFabArgs tn(MAP(source_depthShift p)xs)(source_depthShift p major)nf=\n   MAP(source_depthShift p)(source_etaFabArgs tn xs major nf)");
  ("Source_shift_major_branches.SOURCE_ETA_FAB_ARGS_FRAME", "!d tn xs major nf. ALL(source_frame d)xs /\\ source_frame d major ==>\n   ALL(source_frame d)(source_etaFabArgs tn xs major nf)");
  ("Source_shift_major_branches.SOURCE_AND_FAB_ARGS_FRAME", "!d tn xs major. ALL(source_frame d)xs /\\ source_frame d major ==>\n   ALL(source_frame d)(APPEND xs[EProj tn 0 major;EProj tn 1 major])");
  ("Source_shift_major_branches.SOURCE_DEPTH_AND_FAB_ARGS", "!tn xs major p. APPEND(MAP(source_depthShift p)xs)[EProj tn 0(source_depthShift p major);EProj tn 1(source_depthShift p major)]=\n   MAP(source_depthShift p)(APPEND xs[EProj tn 0 major;EProj tn 1 major])");
  ("Source_shift_major_branches.SOURCE_DEPTH_MAJOR_AFTER", "!env r mode branch rl cvj cnP tn cvT caps p d major tm.\n   source_callsShift env r /\\ source_callsFrames env r /\\ p<=d /\\ source_frame d major /\\ source_frame d tm ==>\n   source_majorAfter mode r env(SUC d)branch rl cvj cnP tn cvT caps(source_depthShift p major)(source_depthShift p tm)=\n   source_depthMap(source_depthShift p)(source_majorAfter mode r env d branch rl cvj cnP tn cvT caps major tm)");
  ("Source_shift_major_branches.SOURCE_MAJOR_AFTER_FRAME", "!mode r env d branch rl cvj cnP tn cvT caps major tm v. source_frame d major /\\\n   source_majorAfter mode r env d branch rl cvj cnP tn cvT caps major tm=INR v ==> source_frame d v")
]
let actual_exports = List.concat [
  List.map (fun (n,th) -> "Source_refinement_inference." ^ n,th) Source_refinement_inference.source_refinement_inference_theorems;
  List.map (fun (n,th) -> "Source_cached_control." ^ n,th) Source_cached_control.source_cached_control_theorems;
  List.map (fun (n,th) -> "Source_cached_invariant." ^ n,th) Source_cached_invariant.source_cached_invariant_theorems;
  List.map (fun (n,th) -> "Source_cached_level_operation." ^ n,th) Source_cached_level_operation.source_cached_level_operation_theorems;
  List.map (fun (n,th) -> "Source_inference_frame_atoms." ^ n,th) Source_inference_frame_atoms.source_inference_frame_atoms_theorems;
  List.map (fun (n,th) -> "Source_inference_frame_compound." ^ n,th) Source_inference_frame_compound.source_inference_frame_compound_theorems;
  List.map (fun (n,th) -> "Source_inference_frames." ^ n,th) Source_inference_frames.source_inference_frames_theorems;
  List.map (fun (n,th) -> "Source_normal_frames." ^ n,th) Source_normal_frames.source_normal_frames_theorems;
  List.map (fun (n,th) -> "Source_normal_loop_frames." ^ n,th) Source_normal_loop_frames.source_normal_loop_frames_theorems;
  List.map (fun (n,th) -> "Source_shift_bulk." ^ n,th) Source_shift_bulk.source_shift_bulk_theorems;
  List.map (fun (n,th) -> "Source_shift_eager." ^ n,th) Source_shift_eager.source_shift_eager_theorems;
  List.map (fun (n,th) -> "Source_shift_leaves." ^ n,th) Source_shift_leaves.source_shift_leaves_theorems;
  List.map (fun (n,th) -> "Source_shift_infer_guards." ^ n,th) Source_shift_infer_guards.source_shift_infer_guards_theorems;
  List.map (fun (n,th) -> "Source_shift_infer_checks." ^ n,th) Source_shift_infer_checks.source_shift_infer_checks_theorems;
  List.map (fun (n,th) -> "Source_shift_application." ^ n,th) Source_shift_application.source_shift_application_theorems;
  List.map (fun (n,th) -> "Source_shift_reduction." ^ n,th) Source_shift_reduction.source_shift_reduction_theorems;
  List.map (fun (n,th) -> "Source_hoist_walk." ^ n,th) Source_hoist_walk.source_hoist_walk_theorems;
  List.map (fun (n,th) -> "Source_hoist_measure." ^ n,th) Source_hoist_measure.source_hoist_measure_theorems;
  List.map (fun (n,th) -> "Source_hoist_adequacy." ^ n,th) Source_hoist_adequacy.source_hoist_adequacy_theorems;
  List.map (fun (n,th) -> "Source_shift_spine." ^ n,th) Source_shift_spine.source_shift_spine_theorems;
  List.map (fun (n,th) -> "Source_shift_iota_lists." ^ n,th) Source_shift_iota_lists.source_shift_iota_lists_theorems;
  List.map (fun (n,th) -> "Source_shift_fire_check." ^ n,th) Source_shift_fire_check.source_shift_fire_check_theorems;
  List.map (fun (n,th) -> "Source_shift_iota_prepared." ^ n,th) Source_shift_iota_prepared.source_shift_iota_prepared_theorems;
  List.map (fun (n,th) -> "Source_major_branches." ^ n,th) Source_major_branches.source_major_branches_theorems;
  List.map (fun (n,th) -> "Source_shift_guards." ^ n,th) Source_shift_guards.source_shift_guards_theorems;
  List.map (fun (n,th) -> "Source_shift_reader_wrappers." ^ n,th) Source_shift_reader_wrappers.source_shift_reader_wrappers_theorems;
  List.map (fun (n,th) -> "Source_shift_prop_reader." ^ n,th) Source_shift_prop_reader.source_shift_prop_reader_theorems;
  List.map (fun (n,th) -> "Source_shift_proof_irrel." ^ n,th) Source_shift_proof_irrel.source_shift_proof_irrel_theorems;
  List.map (fun (n,th) -> "Source_shift_fabrication." ^ n,th) Source_shift_fabrication.source_shift_fabrication_theorems;
  List.map (fun (n,th) -> "Source_shift_structure." ^ n,th) Source_shift_structure.source_shift_structure_theorems;
  List.map (fun (n,th) -> "Source_shift_major_branches." ^ n,th) Source_shift_major_branches.source_shift_major_branches_theorems
]
let declaration_expected = [
  ("Source_cached_control.SOURCE_MODE_MEMOS_EMPTY", true, "source_modeMemosEmpty=SourceModeMemos(\\e. NONE)(\\e. NONE)(\\e. NONE)(\\e. NONE)(\\e. NONE)(\\p. NONE)", Source_cached_control.SOURCE_MODE_MEMOS_EMPTY);
  ("Source_cached_control.SOURCE_CACHED_EMPTY", true, "source_cachedEmpty=SourceCachedState(\\k. NONE)(\\k. NONE)(\\k. NONE)source_modeMemosEmpty\n   (\\l. NONE)(\\l. NONE)(\\p. NONE)(\\p. NONE)source_modeMemosEmpty", Source_cached_control.SOURCE_CACHED_EMPTY);
  ("Source_cached_control.SOURCE_CACHED_WITH_EAGER", true, "source_cachedWithEager mode (body:source_cached_state->source_error+(A#source_cached_state)) st=\n   let entry=source_cachedEnterEager(source_eagerMode mode)st in\n   match body(SND entry) with INL err -> INL err | INR(value,next) ->\n    INR(value,source_cachedLeaveEager next(FST entry))", Source_cached_control.SOURCE_CACHED_WITH_EAGER);
  ("Source_cached_control.SOURCE_CACHED_FLUSH_RUN", true, "source_cachedFlush st=INR(T,source_cachedFlushed st):source_error+(bool#source_cached_state)", Source_cached_control.SOURCE_CACHED_FLUSH_RUN);
  ("Source_cached_invariant.SOURCE_CACHED_RESIDUE", true, "source_cachedResidue st <=>\n   (!u v. source_cachedSimp st u=SOME v ==> v=uc_simplify u) /\\\n   (!u b. source_cachedNonzero st u=SOME b ==> b=uc_nonzero u) /\\\n   (!l r b. source_cachedEquiv st(l,r)=SOME b ==> uc_equiv l r=SOME b)", Source_cached_invariant.SOURCE_CACHED_RESIDUE);
  ("Source_cached_invariant.SOURCE_CACHED_OK", true, "source_cachedOK mode env st <=>\n   (!n us value. source_cachedTypes st(n,us)=SOME value ==> ?ci.\n     Env_find env n=SOME ci /\\\n     value=source_instantiateLevels(cv_lparams(toConstantVal ci))us(cv_type(toConstantVal ci))) /\\\n   (!n us value. source_cachedValues st(n,us)=SOME value ==> ?cv body hint.\n     Env_find env n=SOME(CIDefn cv body hint) /\\\n     value=source_instantiateLevels(cv_lparams cv)us body) /\\\n   (!c j us value. source_cachedRules st(c,j,us)=SOME value ==> ?cv mi rp rules rl.\n     Env_find env c=SOME(CIRec cv mi rp rules) /\\ source_findRecRule rules j=SOME rl /\\\n     value=source_instantiateLevels(cv_lparams cv)us(rr_rhs rl)) /\\\n   source_cachedModeOK mode env(source_cachedActive st) /\\\n   source_cachedResidue st /\\\n   (!k vs d value. source_cachedInst st(k,vs,d)=SOME value ==>\n     value=source_instantiateList vs k d) /\\\n   source_cachedModeOK(source_toEager mode)env(source_cachedEager st)", Source_cached_invariant.SOURCE_CACHED_OK);
  ("Source_cached_level_operation.SOURCE_MEMO_BACKED", true, "source_memoBacked (P:A->B->bool) memo <=> !key value. memo key=SOME value ==> P key value", Source_cached_level_operation.SOURCE_MEMO_BACKED);
  ("Source_cached_level_operation.SOURCE_MEMO_INSERT", true, "source_memoInsert (key:A) (value:B) memo = (\\query. if query=key then SOME value else memo query)", Source_cached_level_operation.SOURCE_MEMO_INSERT);
  ("Source_cached_level_operation.SOURCE_CACHED_SIMPLIFY_MAP", true, "source_cachedSimplifyMap u memo = match memo u with\n    SOME value -> (value,memo)\n   | NONE -> let value=uc_simplify u in (value,source_memoInsert u value memo)", Source_cached_level_operation.SOURCE_CACHED_SIMPLIFY_MAP);
  ("Source_cached_level_operation.SOURCE_CACHED_EQUIV_RESULT", true, "source_cachedEquivResult (l:klevel) (r:klevel) left right =\n   if left=right then SOME T else\n    uc_and(uc_leqCore 10000 left right 0 0)(\\unused. uc_leqCore 10000 right left 0 0)", Source_cached_level_operation.SOURCE_CACHED_EQUIV_RESULT);
  ("Source_cached_level_operation.SOURCE_CACHED_EQUIV_M", true, "source_cachedEquivM l r st =\n   if l=r then INR(SOME T,st) else\n    match source_cachedEquiv st(l,r) with\n      SOME value -> INR(SOME value,st)\n     | NONE ->\n       let first=source_cachedSimplifyMap l(source_cachedSimp st) in\n       let second=source_cachedSimplifyMap r(SND first) in\n       let answer=source_cachedEquivResult l r(FST first)(FST second) in\n       let eqv=match answer with NONE -> source_cachedEquiv st\n         | SOME value -> source_memoInsert(l,r)value(source_cachedEquiv st) in\n       INR(answer,source_cachedLevelUpdate(SND second)eqv st):\n         source_error+((bool option)#source_cached_state)", Source_cached_level_operation.SOURCE_CACHED_EQUIV_M);
  ("Source_inference_frame_atoms.SOURCE_FRAME_RESULT", true, "source_frameResult d (res:source_error+kexpr) <=> !v. res=INR v ==> source_frame d v", Source_inference_frame_atoms.SOURCE_FRAME_RESULT);
  ("Source_shift_leaves.SOURCE_DEPTH_LEAF", true, "source_depthLeaf p(l:num#kexpr)=if p<=FST l then(SUC(FST l),source_depthShift p(SND l))else l", Source_shift_leaves.SOURCE_DEPTH_LEAF);
  ("Source_hoist_walk.SOURCE_H_MEASURE", true, "source_hMeasure i degree target stack=source_hRemaining i target*SUC degree+LENGTH stack", Source_hoist_walk.SOURCE_H_MEASURE);
  ("Source_hoist_adequacy.SOURCE_H_WALK", true, "source_hWalk i degree edges target stack=source_hWalkFuel(source_hMeasure i degree target stack)i edges target stack", Source_hoist_adequacy.SOURCE_H_WALK);
  ("Source_major_branches.SOURCE_MAJOR_AFTER", true, "source_majorAfter mode r env d branch rl cvj cnP tn cvT caps major tm = match branch with\n  SourceMajorK -> (match getAppFn tm with EConst tn' us ->\n    if tn'=tn /\\ LENGTH(cv_lparams cvj)=LENGTH us then\n     if cnP<=LENGTH(getAppArgs tm) then source_checkedFabrication mode r env d tm major\n       (mkAppN(EConst(rr_ctor rl)us)(rule_take cnP(getAppArgs tm))) else INR major\n    else INR major | _ -> INR major)\n  | SourceMajorEta -> (match getAppFn tm with EConst tn' us ->\n    if tn'=tn /\\ LENGTH(getAppArgs tm)=caps_etaParams caps /\\ LENGTH us=LENGTH(cv_lparams cvT) /\\\n     source_capsNeverZero(cv_lparams cvT)us caps /\\ ~(MEM tn source_reservedBasisNames) /\\\n     ~(MEM(caps_etaCtor caps)source_reservedBasisNames) /\\ source_towerSlotsAll env tn(caps_etaFields caps) then\n      let fab=mkAppN(EConst(caps_etaCtor caps)us)(source_etaFabArgs tn(getAppArgs tm)major(caps_etaFields caps)) in\n      if source_scopeAllowed d fab major then INR fab else INR major\n    else INR major | _ -> INR major)\n  | SourceMajorAnd -> (match getAppFn tm with EConst tn' us ->\n    if tn'=tn /\\ LENGTH(getAppArgs tm)=cnP /\\ LENGTH(cv_lparams cvj)=LENGTH us /\\\n     source_andRescueSlots env(rr_ctor rl)cnP us then\n      source_checkedFabrication mode r env d tm major\n       (mkAppN(EConst(rr_ctor rl)us)(APPEND(getAppArgs tm)[EProj tn 0 major;EProj tn 1 major]))\n    else INR major | _ -> INR major)", Source_major_branches.SOURCE_MAJOR_AFTER);
  ("Source_major_branches.SOURCE_MAJOR_TYPED", true, "source_majorTyped mode r env d branch rl cvj cnP tn cvT caps major =\n   source_bind(source_call_inferio r env d major)(\\tm.\n    source_bind(source_call_whnf r env d tm)(\\w. source_majorAfter mode r env d branch rl cvj cnP tn cvT caps major w))", Source_major_branches.SOURCE_MAJOR_TYPED);
  ("Source_major_branches.SOURCE_MAJOR_CONVERSION", true, "source_majorConversion mode r env d (recName:kname) rules major = if source_isCtorApp env major then INR major else\n   match rules with [rl] -> (match Env_find env(rr_ctor rl) with SOME(CICtor cvj cnP cnF) ->\n    (match getAppFn(source_piResult(cv_type cvj)) with EConst tn tus -> (match Env_find env tn with\n     SOME(CIIndAll cvT caps) ->\n      if rr_k rl then source_majorTyped mode r env d SourceMajorK rl cvj cnP tn cvT caps major else\n      if rr_eta rl then source_majorTyped mode r env d SourceMajorEta rl cvj cnP tn cvT caps major else\n      if tn=source_andName then source_majorTyped mode r env d SourceMajorAnd rl cvj cnP tn cvT caps major else INR major\n     | _ -> INR major) | _ -> INR major) | _ -> INR major) | _ -> INR major", Source_major_branches.SOURCE_MAJOR_CONVERSION);
  ("Source_cached_control.SOURCE_CACHED_TYPES", false, "!ty val rule active simp nz eqv inst eager. source_cachedTypes(SourceCachedState ty val rule active simp nz eqv inst eager)=ty", Source_cached_control.SOURCE_CACHED_TYPES);
  ("Source_cached_control.SOURCE_CACHED_VALUES", false, "!ty val rule active simp nz eqv inst eager. source_cachedValues(SourceCachedState ty val rule active simp nz eqv inst eager)=val", Source_cached_control.SOURCE_CACHED_VALUES);
  ("Source_cached_control.SOURCE_CACHED_RULES", false, "!ty val rule active simp nz eqv inst eager. source_cachedRules(SourceCachedState ty val rule active simp nz eqv inst eager)=rule", Source_cached_control.SOURCE_CACHED_RULES);
  ("Source_cached_control.SOURCE_CACHED_ACTIVE", false, "!ty val rule active simp nz eqv inst eager. source_cachedActive(SourceCachedState ty val rule active simp nz eqv inst eager)=active", Source_cached_control.SOURCE_CACHED_ACTIVE);
  ("Source_cached_control.SOURCE_CACHED_SIMP", false, "!ty val rule active simp nz eqv inst eager. source_cachedSimp(SourceCachedState ty val rule active simp nz eqv inst eager)=simp", Source_cached_control.SOURCE_CACHED_SIMP);
  ("Source_cached_control.SOURCE_CACHED_NONZERO", false, "!ty val rule active simp nz eqv inst eager. source_cachedNonzero(SourceCachedState ty val rule active simp nz eqv inst eager)=nz", Source_cached_control.SOURCE_CACHED_NONZERO);
  ("Source_cached_control.SOURCE_CACHED_EQUIV", false, "!ty val rule active simp nz eqv inst eager. source_cachedEquiv(SourceCachedState ty val rule active simp nz eqv inst eager)=eqv", Source_cached_control.SOURCE_CACHED_EQUIV);
  ("Source_cached_control.SOURCE_CACHED_INST", false, "!ty val rule active simp nz eqv inst eager. source_cachedInst(SourceCachedState ty val rule active simp nz eqv inst eager)=inst", Source_cached_control.SOURCE_CACHED_INST);
  ("Source_cached_control.SOURCE_CACHED_EAGER", false, "!ty val rule active simp nz eqv inst eager. source_cachedEager(SourceCachedState ty val rule active simp nz eqv inst eager)=eager", Source_cached_control.SOURCE_CACHED_EAGER);
  ("Source_cached_control.SOURCE_CACHED_FLUSHED", false, "!ty val rule active simp nz eqv inst eager.\n   source_cachedFlushed(SourceCachedState ty val rule active simp nz eqv inst eager)=\n   SourceCachedState(\\k. NONE)(\\k. NONE)(\\k. NONE)source_modeMemosEmpty simp nz eqv(\\p. NONE)source_modeMemosEmpty", Source_cached_control.SOURCE_CACHED_FLUSHED);
  ("Source_cached_control.SOURCE_CACHED_ENTER_EAGER", false, "!ty val rule active simp nz eqv inst eager already.\n   source_cachedEnterEager already(SourceCachedState ty val rule active simp nz eqv inst eager)=\n   if already then(NONE,SourceCachedState ty val rule active simp nz eqv inst eager)\n   else(SOME active,SourceCachedState ty val rule eager simp nz eqv inst source_modeMemosEmpty)", Source_cached_control.SOURCE_CACHED_ENTER_EAGER);
  ("Source_cached_control.SOURCE_CACHED_LEAVE_EAGER", false, "!ty val rule active simp nz eqv inst eager saved.\n   source_cachedLeaveEager(SourceCachedState ty val rule active simp nz eqv inst eager)saved=\n   match saved with NONE -> SourceCachedState ty val rule active simp nz eqv inst eager\n    | SOME plain -> SourceCachedState ty val rule plain simp nz eqv inst active", Source_cached_control.SOURCE_CACHED_LEAVE_EAGER);
  ("Source_cached_invariant.SOURCE_CACHED_MODE_OK", false, "!mode env wc cheap wh infer io eq.\n  source_cachedModeOK mode env(SourceModeMemos wc cheap wh infer io eq) <=>\n   (!k v. wc k=SOME v ==> ?fuel. !d. source_wscoped d k ==>\n     source_call_whnfcore(source_pureKnot mode fuel)F env d k=INR v) /\\\n   (!k v. cheap k=SOME v ==> ?fuel. !d. source_wscoped d k ==>\n     source_call_whnfcore(source_pureKnot mode fuel)T env d k=INR v) /\\\n   (!k v. wh k=SOME v ==> ?fuel. !d. source_wscoped d k ==>\n     source_call_whnf(source_pureKnot mode fuel)env d k=INR v) /\\\n   (!k v. infer k=SOME v ==> ?fuel. !d. source_wscoped d k ==>\n     source_call_infer(source_pureKnot mode fuel)env d k=INR v) /\\\n   (!k v. io k=SOME v ==> ?fuel. !d. source_wscoped d k ==>\n     source_call_inferio(source_pureKnot mode fuel)env d k=INR v) /\\\n   (!a b value. eq(a,b)=SOME value ==> ?fuel. !d.\n     source_wscoped d a /\\ source_wscoped d b ==>\n     source_call_defeq(source_pureKnot mode fuel)env d a b=INR value)", Source_cached_invariant.SOURCE_CACHED_MODE_OK);
  ("Source_cached_level_operation.SOURCE_CACHED_LEVEL_UPDATE", false, "!ty val rule active simp nz eqv inst eager simp' eqv'.\n  source_cachedLevelUpdate simp' eqv'(SourceCachedState ty val rule active simp nz eqv inst eager)=\n   SourceCachedState ty val rule active simp' nz eqv' inst eager", Source_cached_level_operation.SOURCE_CACHED_LEVEL_UPDATE);
  ("Source_hoist_walk.SOURCE_H_PENDING", false, "(!i. source_hPending i NONE <=> T) /\\ (!i t. source_hPending i(SOME t) <=> i<t)", Source_hoist_walk.SOURCE_H_PENDING);
  ("Source_hoist_walk.SOURCE_H_AT", false, "(!k. source_hAt [] k=NONE) /\\\n  (!slot rest k. source_hAt(CONS slot rest)k=if k=0 then slot else source_hAt rest(PRE k))", Source_hoist_walk.SOURCE_H_AT);
  ("Source_hoist_walk.SOURCE_H_REMAINING", false, "(!i. source_hRemaining i []=0) /\\\n  (!slot rest i. source_hRemaining i(CONS slot rest)=if source_hPending i slot then SUC(source_hRemaining i rest) else source_hRemaining i rest)", Source_hoist_walk.SOURCE_H_REMAINING);
  ("Source_hoist_walk.SOURCE_H_MARK", false, "(!k i. source_hMark [] k i=[]) /\\\n  (!slot rest k i. source_hMark(CONS slot rest)k i=if k=0 then CONS(SOME i)rest else CONS slot(source_hMark rest(PRE k)i))", Source_hoist_walk.SOURCE_H_MARK);
  ("Source_hoist_walk.SOURCE_H_WALK_FUEL", false, "(!i edges target stack. source_hWalkFuel 0 i edges target stack=target) /\\\n  (!fuel i edges target stack. source_hWalkFuel(SUC fuel)i edges target stack=match stack with [] -> target | CONS k rest ->\n    if source_hPending i(source_hAt target k) then source_hWalkFuel fuel i edges(source_hMark target k i)(APPEND(REVERSE(edges k))rest)\n    else source_hWalkFuel fuel i edges target rest)", Source_hoist_walk.SOURCE_H_WALK_FUEL)
]
let registration_witnesses = [
  ("Source_cached_control.SOURCE_MODE_MEMOS_EMPTY", Source_cached_control.SOURCE_MODE_MEMOS_EMPTY);
  ("Source_cached_control.SOURCE_CACHED_EMPTY", Source_cached_control.SOURCE_CACHED_EMPTY);
  ("Source_cached_control.SOURCE_CACHED_WITH_EAGER", Source_cached_control.SOURCE_CACHED_WITH_EAGER);
  ("Source_cached_control.SOURCE_CACHED_FLUSH_RUN", Source_cached_control.SOURCE_CACHED_FLUSH_RUN);
  ("Source_cached_control.SOURCE_CACHED_TYPES", Source_cached_control.SOURCE_CACHED_TYPES);
  ("Source_cached_control.SOURCE_CACHED_VALUES", Source_cached_control.SOURCE_CACHED_VALUES);
  ("Source_cached_control.SOURCE_CACHED_RULES", Source_cached_control.SOURCE_CACHED_RULES);
  ("Source_cached_control.SOURCE_CACHED_ACTIVE", Source_cached_control.SOURCE_CACHED_ACTIVE);
  ("Source_cached_control.SOURCE_CACHED_SIMP", Source_cached_control.SOURCE_CACHED_SIMP);
  ("Source_cached_control.SOURCE_CACHED_NONZERO", Source_cached_control.SOURCE_CACHED_NONZERO);
  ("Source_cached_control.SOURCE_CACHED_EQUIV", Source_cached_control.SOURCE_CACHED_EQUIV);
  ("Source_cached_control.SOURCE_CACHED_INST", Source_cached_control.SOURCE_CACHED_INST);
  ("Source_cached_control.SOURCE_CACHED_EAGER", Source_cached_control.SOURCE_CACHED_EAGER);
  ("Source_cached_control.SOURCE_CACHED_FLUSHED", Source_cached_control.SOURCE_CACHED_FLUSHED);
  ("Source_cached_control.SOURCE_CACHED_ENTER_EAGER", Source_cached_control.SOURCE_CACHED_ENTER_EAGER);
  ("Source_cached_control.SOURCE_CACHED_LEAVE_EAGER", Source_cached_control.SOURCE_CACHED_LEAVE_EAGER);
  ("Source_cached_control.source_mode_memos_INDUCT", Source_cached_control.source_mode_memos_INDUCT);
  ("Source_cached_control.source_mode_memos_RECURSION", Source_cached_control.source_mode_memos_RECURSION);
  ("Source_cached_control.source_cached_state_INDUCT", Source_cached_control.source_cached_state_INDUCT);
  ("Source_cached_control.source_cached_state_RECURSION", Source_cached_control.source_cached_state_RECURSION);
  ("Source_cached_invariant.SOURCE_CACHED_RESIDUE", Source_cached_invariant.SOURCE_CACHED_RESIDUE);
  ("Source_cached_invariant.SOURCE_CACHED_OK", Source_cached_invariant.SOURCE_CACHED_OK);
  ("Source_cached_invariant.SOURCE_CACHED_MODE_OK", Source_cached_invariant.SOURCE_CACHED_MODE_OK);
  ("Source_cached_level_operation.SOURCE_MEMO_BACKED", Source_cached_level_operation.SOURCE_MEMO_BACKED);
  ("Source_cached_level_operation.SOURCE_MEMO_INSERT", Source_cached_level_operation.SOURCE_MEMO_INSERT);
  ("Source_cached_level_operation.SOURCE_CACHED_SIMPLIFY_MAP", Source_cached_level_operation.SOURCE_CACHED_SIMPLIFY_MAP);
  ("Source_cached_level_operation.SOURCE_CACHED_EQUIV_RESULT", Source_cached_level_operation.SOURCE_CACHED_EQUIV_RESULT);
  ("Source_cached_level_operation.SOURCE_CACHED_EQUIV_M", Source_cached_level_operation.SOURCE_CACHED_EQUIV_M);
  ("Source_cached_level_operation.SOURCE_CACHED_LEVEL_UPDATE", Source_cached_level_operation.SOURCE_CACHED_LEVEL_UPDATE);
  ("Source_inference_frame_atoms.SOURCE_FRAME_RESULT", Source_inference_frame_atoms.SOURCE_FRAME_RESULT);
  ("Source_shift_leaves.SOURCE_DEPTH_LEAF", Source_shift_leaves.SOURCE_DEPTH_LEAF);
  ("Source_hoist_walk.SOURCE_H_MEASURE", Source_hoist_walk.SOURCE_H_MEASURE);
  ("Source_hoist_walk.SOURCE_H_PENDING", Source_hoist_walk.SOURCE_H_PENDING);
  ("Source_hoist_walk.SOURCE_H_AT", Source_hoist_walk.SOURCE_H_AT);
  ("Source_hoist_walk.SOURCE_H_REMAINING", Source_hoist_walk.SOURCE_H_REMAINING);
  ("Source_hoist_walk.SOURCE_H_MARK", Source_hoist_walk.SOURCE_H_MARK);
  ("Source_hoist_walk.SOURCE_H_WALK_FUEL", Source_hoist_walk.SOURCE_H_WALK_FUEL);
  ("Source_hoist_walk.SOURCE_H_RUN_RULES", Source_hoist_walk.SOURCE_H_RUN_RULES);
  ("Source_hoist_walk.SOURCE_H_RUN_INDUCT", Source_hoist_walk.SOURCE_H_RUN_INDUCT);
  ("Source_hoist_walk.SOURCE_H_RUN_CASES", Source_hoist_walk.SOURCE_H_RUN_CASES);
  ("Source_hoist_adequacy.SOURCE_H_WALK", Source_hoist_adequacy.SOURCE_H_WALK);
  ("Source_major_branches.SOURCE_MAJOR_AFTER", Source_major_branches.SOURCE_MAJOR_AFTER);
  ("Source_major_branches.SOURCE_MAJOR_TYPED", Source_major_branches.SOURCE_MAJOR_TYPED);
  ("Source_major_branches.SOURCE_MAJOR_CONVERSION", Source_major_branches.SOURCE_MAJOR_CONVERSION);
  ("Source_major_branches.source_major_branch_INDUCT", Source_major_branches.source_major_branch_INDUCT);
  ("Source_major_branches.source_major_branch_RECURSION", Source_major_branches.source_major_branch_RECURSION)
]
let encode = Native_dynamic_restore_stage2_prestate.encode
let rec split_prefix n xs =
  if n = 0 then [],xs else match xs with
  | [] -> failwith "DYNAMIC RESTORE STAGE2: definition prefix truncated"
  | h::t -> let a,b = split_prefix (n-1) t in h::a,b
let same_conclusions left right =
  List.length left = List.length right &&
  List.for_all2 (fun a b -> aconv (concl a) (concl b)) left right
let () =
  if List.map fst actual_exports <> List.map fst expected_exports ||
     List.length actual_exports <> 146
  then failwith "DYNAMIC RESTORE STAGE2: wrong ordered export set";
  List.iter2 (fun (name,th) (_,quoted) ->
    let expected = parse_term quoted in
    if hyp th <> [] || frees (concl th) <> [] || frees expected <> [] ||
       not (aconv expected (concl th))
    then failwith ("DYNAMIC RESTORE STAGE2: wrong or nonclosed theorem " ^ name);
    Printf.printf "[DYNAMIC RESTORE STAGE2 EXPECTED] %s %s\n%!" name (encode expected);
    Printf.printf "[DYNAMIC RESTORE STAGE2 EXPORT] %s %s\n%!" name (encode (concl th)))
    actual_exports expected_exports;
  List.iter (fun (name,close,quoted,th) ->
    let parsed = parse_term quoted in
    let expected = if close then list_mk_forall (frees parsed,parsed) else parsed in
    if hyp th <> [] || not (aconv expected (concl th))
    then failwith ("DYNAMIC RESTORE STAGE2: source declaration mismatch " ^ name);
    Printf.printf "[DYNAMIC RESTORE STAGE2 DECLARATION EXPECTED] %s %s\n%!" name (encode expected);
    Printf.printf "[DYNAMIC RESTORE STAGE2 DECLARATION ACTUAL] %s %s\n%!" name (encode (concl th))) declaration_expected;
  List.iter (fun (name,th) ->
    if hyp th <> [] then failwith ("DYNAMIC RESTORE STAGE2: open registration witness " ^ name);
    Printf.printf "[DYNAMIC RESTORE STAGE2 REGISTRATION WITNESS] %s %s\n%!" name (encode (concl th))) registration_witnesses;
  Native_dynamic_restore_stage2_prestate.check_closed_state ();
  let prior = Native_dynamic_restore_stage2_prestate.before_definitions in
  let current = definitions () in
  let delta = List.length current - List.length prior in
  if delta < 18 then failwith "DYNAMIC RESTORE STAGE2: missing declared definitions";
  let added,retained = split_prefix delta current in
  if not (same_conclusions prior retained) then
    failwith "DYNAMIC RESTORE STAGE2: prior definition conclusions/order changed";
  if not (same_conclusions Native_dynamic_restore_stage2_prestate.before_rewrites (basic_rewrites ())) then
    failwith "DYNAMIC RESTORE STAGE2: changed basic rewrite conclusions/order";
  let old_axioms = Native_dynamic_restore_stage2_prestate.before_axioms in
  let new_axioms = List.map concl (axioms ()) in
  if List.length old_axioms <> List.length new_axioms ||
     not (List.for_all2 aconv old_axioms new_axioms) then
    failwith "DYNAMIC RESTORE STAGE2: changed ordered axiom conclusions";
  List.iteri (fun i tm ->
    Printf.printf "[DYNAMIC RESTORE STAGE2 AFTER AXIOM] %d %s\n%!" i (encode tm)) new_axioms;
  List.iteri (fun i th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith "DYNAMIC RESTORE STAGE2: nonclosed generated definition";
    Printf.printf "[DYNAMIC RESTORE STAGE2 NEW DEFINITION] %d %s\n%!" i (encode (concl th))) added;
  let old_types = Native_dynamic_restore_stage2_prestate.before_types in
  let old_constants = Native_dynamic_restore_stage2_prestate.before_constants in
  if not (List.for_all (fun p -> List.mem p (types ())) old_types) ||
     not (List.for_all (fun p -> List.mem p (constants ())) old_constants) then
    failwith "DYNAMIC RESTORE STAGE2: prior type/constant registry changed";
  let new_types = List.filter (fun p -> not (List.mem p old_types)) (types ()) in
  let new_constants = List.filter (fun p -> not (List.mem p old_constants)) (constants ()) in
  if List.sort compare new_types <>
     List.sort compare [("source_mode_memos",0);("source_cached_state",0);("source_major_branch",0)]
  then failwith "DYNAMIC RESTORE STAGE2: unexpected datatype registry delta";
  List.iteri (fun i (name,arity) ->
    Printf.printf "[DYNAMIC RESTORE STAGE2 NEW TYPE] %d %s %d\n%!" i
      (Native_foundation_export_audit.native_export_hex name) arity) new_types;
  List.iteri (fun i (name,ty) ->
    Printf.printf "[DYNAMIC RESTORE STAGE2 NEW CONSTANT] %d %s\n%!" i
      (Native_foundation_export_audit.native_export_hex
        (Native_foundation_export_audit.native_export_atom name ^
         Native_foundation_export_audit.native_export_type ty))) new_constants;
  Printf.printf "[DYNAMIC RESTORE STAGE2 STATE DELTA] definitions_before=%d definitions_after=%d new_definitions=%d new_constants=%d new_types=%d declaration_pairs=37 registration_witnesses=46 independent_delta_review_pending=true\n%!"
    (List.length prior) (List.length current) delta (List.length new_constants) (List.length new_types);
  Printf.printf "[DYNAMIC RESTORE STAGE2 EXPORT AUDIT PASS] closed_exports=146 exactly_three_source_axioms=true state_delta_recorded=true\n%!"
