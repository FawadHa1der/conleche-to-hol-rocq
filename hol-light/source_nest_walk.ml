(* The complete fueled uniform positivity walk, including container recursion. *)
open Con_leche;;
open Source_syntax;;
open Source_inference;;
open Source_block_telescope;;
open Source_nest_records;;
open Source_nest_syntax;;
open Source_nest_context;;
open Source_nest_fields;;
open Source_nest_frames;;
let SOURCE_NEST_POS = new_recursive_definition num_RECURSION
 `(!r env ctx prog dep kb e st. source_nestPos r env ctx 0 prog dep kb e st=
    (source_fail SourceUnsupported SourcePositivityFuel:source_error+(source_nest_kind#(kexpr#source_nest_state)))) /\
  (!fuel r env ctx prog dep kb e st. source_nestPos r env ctx(SUC fuel)prog dep kb e st=
   let hi=source_hiAt ctx(LENGTH prog) in
   source_bind(source_call_whnf r env dep e)(\w.
   if ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)hi w then
    INR(SourceOrdinary,((if source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)hi e then w else e),st))
   else match w with
    EForall a b -> source_bind(source_guard(~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)hi a)SourceInvalid SourceNegativeOccurrence)(\unused.
     source_bind(source_nestPos r env ctx fuel prog(SUC dep)(SUC kb)(source_inst1(EFVar dep a)0 b)st)(\q.
      INR(FST q,(EForall a(source_abstract1 dep 0(FST(SND q))),SND(SND q)))))
    | _ -> let args=getAppArgs w in match getAppFn w with
      EFVar i ty -> source_bind(source_unwrap SourceInvalid SourceNonValidOccurrence(source_nestHoleAt ctx prog i))(\h.
       source_bind(source_guard(ALL(\x. ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)hi x)args /\
         LENGTH args+LENGTH(source_keyArgs(source_holeKey h))=source_nestArity ctx(source_keyName(source_holeKey h)))SourceInvalid SourceNonValidOccurrence)(\unused.
        INR((if i<source_hiAt ctx 0 then (if kb=0 then SourceRecursive(i-source_ctxNumParams ctx) else SourceReflexive(i-source_ctxNumParams ctx)) else SourceInProgress),(w,st))))
      | EConst n us -> source_bind(source_guard(~MEM n(source_ctxNames ctx))SourceInvalid SourceNonValidOccurrence)(\unused.
        source_bind(source_nestCont ctx r env(source_nestPos r env ctx fuel)prog kb n us args st)(\q. INR(FST q,(w,SND q))))
      | _ -> source_fail SourceInvalid SourceNonValidOccurrence))`;;
let SOURCE_NEST_POS_ZERO = prove
 (`!r env ctx prog dep kb e st out. ~(source_nestPos r env ctx 0 prog dep kb e st=INR out)`,
  REWRITE_TAC[SOURCE_NEST_POS;SOURCE_FAIL;distinctness "sum"]);;
let SOURCE_NEST_POS_WHNF = prove
 (`!fuel r env ctx prog dep kb e st out. source_nestPos r env ctx(SUC fuel)prog dep kb e st=INR out ==>
   ?w. source_call_whnf r env dep e=INR w`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_POS;LET_DEF;LET_END_DEF] THEN
  ONCE_REWRITE_TAC[SOURCE_BIND_SUCCESS] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:kexpr` (CONJUNCTS_THEN2 ASSUME_TAC(K ALL_TAC))) THEN
  EXISTS_TAC `w:kexpr` THEN ASM_REWRITE_TAC[]);;
let SOURCE_NEST_POS_ORDINARY = prove
 (`!fuel r env ctx prog dep kb e st w.
   source_call_whnf r env dep e=INR w /\
   ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))w ==>
   source_nestPos r env ctx(SUC fuel)prog dep kb e st=
    INR(SourceOrdinary,((if source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))e then w else e),st))`,
  SIMP_TAC[SOURCE_NEST_POS;LET_DEF;LET_END_DEF;SOURCE_BIND_INR]);;
let SOURCE_NEST_POS_NEGATIVE = prove
 (`!fuel r env ctx prog dep kb e st a b.
   source_call_whnf r env dep e=INR(EForall a b) /\
   source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))a ==>
   source_nestPos r env ctx(SUC fuel)prog dep kb e st=source_fail SourceInvalid SourceNegativeOccurrence`,
  SIMP_TAC[SOURCE_NEST_POS;LET_DEF;LET_END_DEF;SOURCE_BIND_INR;SOURCE_NEST_OCC;SOURCE_GUARD;SOURCE_FAIL;SOURCE_BIND_INL]);;
let source_nest_walk_theorems = [
 "SOURCE_NEST_POS_ZERO",SOURCE_NEST_POS_ZERO;
 "SOURCE_NEST_POS_WHNF",SOURCE_NEST_POS_WHNF;
 "SOURCE_NEST_POS_ORDINARY",SOURCE_NEST_POS_ORDINARY;
 "SOURCE_NEST_POS_NEGATIVE",SOURCE_NEST_POS_NEGATIVE];;
let ()=List.iter(fun(name,th) -> if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE NEST WALK VERIFIED] %s\n%!" name)source_nest_walk_theorems;;
