(** Actual bulk and level cache effects in the rich result monad. Cache
    misses compute, capacity clearing and undecided comparison behavior
    are preserved. Only liftFueled creates the source decline diagnostic. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall BlockPositivity LevelCompare SyntaxEquality CachedMap CachedState
 CachedBulk CachedLevels CachedPrimitiveSyntax CachedTelescopeSyntax CachedLevelSubstitution
 ScanTypes SourceDiagnosticResult SourceDiagnosticState.
Import ListNotations BlockInstallation BlockPositivity CachedState CachedBulk CachedLevels.
Unset Implicit Arguments.
Module SourceDiagnosticEffects.
Module R:=SourceDiagnosticResult.
Module S:=SourceDiagnosticState.
Local Opaque CachedBulk.instCCapC UniverseCompare.defaultFuel.
Definition bulk e vs d:S.CheckCM Expr:=fun s=>
  if Nat.leb(bvarBound e)d then R.ret(e,s)else
  match CachedMap.get instKeyDec(instC s)(e,vs,d)with
  |Some v=>R.ret(v,s)
  |None=>let mp:=if List.length(instC s) <? instCCapC then instC s else []in
      let v:=instantiateListC e vs d in R.ret(v,setInst s(CachedMap.put instKeyDec mp(e,vs,d)v))end.
Definition level l r:S.CheckCM(option bool):=fun s=>
  if Level_eqb l r then R.ret(Some true,s)else
  match CachedMap.get levelPairDec(eqvC s)(l,r)with
  |Some b=>R.ret(Some b,s)
  |None=>let '(ls,sm):=simplifyMemo(lsimpC s)l in
         let '(rs,sm):=simplifyMemo sm r in
         let b:=compareSimplified ls rs in R.ret(b,setLevels s sm(saveResult(eqvC s)l r b))end.

Fixpoint levelList ls rs:S.CheckCM(option bool):=match ls,rs with
 |[],[]=>S.ret(Some true)
 |l::ls,r::rs=>S.bind(level l r)(fun b=>match b with Some true=>levelList ls rs|_=>S.ret b end)
 |_,_=>S.ret(Some false)end.
Definition fueled site(o:option bool):S.CheckCM bool:=match o with
 |Some b=>S.ret b|None=>S.lift(R.fail Exhausted site(ScanTypes.bytes("resource limit: fuel exhausted: level comparison"%string)))end.
Definition levels lps us e:=S.ret(CachedLevelSubstitution.instLevelParamsP lps us e).
Definition spine args t e:=S.ret(CachedTelescopeSyntax.instSpineC args t e).
Definition residual e args:=S.ret(CachedTelescopeSyntax.piResidualC e args).
Theorem bulk_refines e vs d:S.Refines(bulk e vs d)(CachedBulk.instListM e vs d).
Proof.
 intro s;unfold S.erase,bulk,CachedBulk.instListM.
 destruct(Nat.leb(bvarBound e)d);[reflexivity|].
 destruct(CachedMap.get instKeyDec(instC s)(e,vs,d));reflexivity.
Qed.
Theorem level_refines l r:S.Refines(level l r)(CachedLevels.isEquivLM l r).
Proof.
 intro s;unfold S.erase,level,CachedLevels.isEquivLM;destruct(Level_eqb l r);[reflexivity|].
 destruct(CachedMap.get levelPairDec(eqvC s)(l,r));[reflexivity|].
 destruct(simplifyMemo(lsimpC s)l)as[ls sm];destruct(simplifyMemo sm r);reflexivity.
Qed.
Theorem list_refines ls:forall rs,S.Refines(levelList ls rs)(CachedLevels.isEquivListLM ls rs).
Proof.
 induction ls;intros[|r rs];try(apply S.ret_refines).
 cbn[levelList CachedLevels.isEquivListLM];apply S.bind_refines;[apply level_refines|intros[[]|];try(apply S.ret_refines);apply IHls].
Qed.
Theorem fueled_refines site o:S.Refines(fueled site o)(fun s=>bind(liftFueled site o)(fun b=>ret(b,s))).
Proof. destruct o;intro s;reflexivity. Qed.
Theorem levels_refines lps us e:S.Refines(levels lps us e)(CachedPrimitiveSyntax.instLevelParamsM lps us e).
Proof. intro s;reflexivity. Qed.
Theorem spine_refines args t e:S.Refines(spine args t e)(CachedTelescopeSyntax.instSpineM args t e).
Proof. intro s;reflexivity. Qed.
Theorem residual_refines e args:S.Refines(residual e args)(CachedTelescopeSyntax.piResidualM e args).
Proof. intro s;reflexivity. Qed.
End SourceDiagnosticEffects.
Print Assumptions SourceDiagnosticEffects.bulk_refines.
Print Assumptions SourceDiagnosticEffects.list_refines.
Print Assumptions SourceDiagnosticEffects.fueled_refines.
