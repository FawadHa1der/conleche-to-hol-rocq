(** Proposition classification keeps every bounded identity-wrapper,
    dependent head-type and gated projection-table read in source order.
    Unknown and negative-only projection results remain distinct. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax LevelCompare IotaExecution PropRead SourceIndex CachedPropRead
 SourcePromiseQueryProgram SourcePromiseIndexQueries.
Import ListNotations UniverseCompare PropRead.
Unset Implicit Arguments.
Module SourcePromisePropRead.
Module Q:=SourcePromiseQueryProgram.
Module I:=SourcePromiseIndexQueries.
Module D:=CachedPropRead.
Definition map A B(f:A->B)(p:Q.Program A):Q.Program B:=Q.bind A B p(fun a=>Q.ret B(f a)).
Theorem map_exact A B f p constants tables:Q.interpret B(map A B f p)constants tables=f(Q.interpret A p constants tables).
Proof. unfold map;rewrite Q.bind_interpret;reflexivity. Qed.
Fixpoint unwrap fuel e:Q.Program Expr:=match fuel with
 |0=>Q.ret Expr e
 |S fuel=>match getAppFn e with
 |EConst c _=>Q.constant Expr c(fun found=>match found with
 |Some(CIDefn _ v _)=>match lamProj 0 v with
 |Some(k,j)=>if(k<=?length(getAppArgs e))&&(length(getAppArgs e)=?k)
 then unwrap fuel(nth(k-1-j)(getAppArgs e)e)else Q.ret Expr e
 |None=>Q.ret Expr e end
 |_=>Q.ret Expr e end)
 |_=>Q.ret Expr e end end.
Fixpoint peel k e:Q.Program(option Expr):=match k with
 |0=>map Expr(option Expr)(@Some Expr)(unwrap 4 e)
 |S k=>match e with
 |EForall _ b=>peel k b
 |_=>Q.bind Expr(option Expr)(unwrap 4 e)(fun unwrapped=>match unwrapped with
 |EForall _ b=>peel k b|_=>Q.ret(option Expr)None end)end end.
Definition headType root d e n:=match e with
 |EConst c us=>Q.constant _ c(fun found=>match found with
 |Some ci=>let cv:=toConstantVal ci in if length us=?length(cv_lparams cv)then
 map _ _ (fun result=>option_map(substPW(cv_lparams cv)us)(residualPW result))(peel n(cv_type cv))
 else Q.ret _ None
 |None=>Q.ret _ None end)
 |EFVar _ ty=>map _ _ residualPW(peel n ty)
 |EBVar i=>if i<?d then match binderDom(d-1-i)root with
 |Some D=>map _ _ residualPW(peel n D)|None=>Q.ret _ None end else Q.ret _ None
 |_=>Q.ret _ None end.
Fixpoint typeSortGo root T d:=match T with
 |EForall _ b=>typeSortGo root b(S d)
 |ESort _=>Q.ret _ (Some Never)
 |R=>headType root d(getAppFn R)(numArgs R)end.
Definition typeSort T:=typeSortGo T T 0.
Definition headProof e:=match e with
 |EConst c us=>Q.constant _ c(fun found=>match found with
 |Some ci=>let cv:=toConstantVal ci in if length us=?length(cv_lparams cv)then
 map _ _ (option_map(substPW(cv_lparams cv)us))(typeSort(cv_type cv))else Q.ret _ None
 |None=>Q.ret _ None end)
 |EFVar _ ty=>typeSort ty
 |ESort _|EForall _ _|ELit _=>Q.ret _ (Some Never)
 |EProj sn i _=>Q.bind _ _ (I.table sn)(fun found=>match found with
 |Some tbl=>if i<?pt_numFields tbl then
 map _ _ (fun result=>match result with Some pw=>if isNever pw then Some pw else None|None=>None end)
 (typeSort(pe_body(ProjTable_entry tbl i)))else Q.ret _ None
 |None=>Q.ret _ None end)
 |_=>Q.ret _ None end.
Fixpoint proof e:=match e with
 |ELam _ b|ELet _ _ b=>proof b|EApp f _=>proof f|h=>headProof h end.
Definition notProof a:=map _ _ (fun result=>match result with Some pw=>negb(isProp pw)|None=>false end)(proof a).
Definition isProof a:=map _ _ (fun result=>match result with Some pw=>isProp pw|None=>false end)(proof a).
Theorem unwrap_exact fe:forall fuel e,Q.interpret _ (unwrap fuel e)(SourceIndex.find fe)(SourceIndex.rawTable fe)=D.unwrapIdDefs fe fuel e.
Proof.
 induction fuel;intro e;[reflexivity|];cbn[unwrap D.unwrapIdDefs].
 destruct(getAppFn e);try reflexivity;cbn[Q.interpret].
 destruct(SourceIndex.find fe n)as[ci|];[destruct ci|];try reflexivity.
 destruct(lamProj 0 value)as[[k j]|];[|reflexivity].
 destruct((k<=?length(getAppArgs e))&&(length(getAppArgs e)=?k));[apply IHfuel|reflexivity].
Qed.
Theorem peel_exact fe:forall k e,Q.interpret _ (peel k e)(SourceIndex.find fe)(SourceIndex.rawTable fe)=D.peelPisW fe k e.
Proof.
 induction k;intro e;[cbn[peel D.peelPisW];rewrite map_exact,unwrap_exact;reflexivity|].
 destruct e;cbn[peel D.peelPisW];try apply IHk.
 all:rewrite Q.bind_interpret,unwrap_exact;destruct(D.unwrapIdDefs fe 4 _);try reflexivity;apply IHk.
Qed.
Theorem head_type_exact fe root d e n:Q.interpret _ (headType root d e n)(SourceIndex.find fe)(SourceIndex.rawTable fe)=D.headTypePW fe root d e n.
Proof.
 unfold headType,D.headTypePW;destruct e;try reflexivity.
 - destruct(n0<?d);[|reflexivity];destruct(binderDom(d-1-n0)root);[rewrite map_exact,peel_exact|];reflexivity.
 - rewrite map_exact,peel_exact;reflexivity.
 - cbn[Q.interpret];destruct(SourceIndex.find fe n0)as[ci|];[|reflexivity].
   destruct(length l=?length(cv_lparams(toConstantVal ci)));[rewrite map_exact,peel_exact|];reflexivity.
Qed.
Theorem type_sort_go_exact fe:forall T root d,Q.interpret _ (typeSortGo root T d)(SourceIndex.find fe)(SourceIndex.rawTable fe)=D.typeSortPWGo fe root T d.
Proof. induction T;intros;cbn[typeSortGo D.typeSortPWGo];try apply head_type_exact;try reflexivity;apply IHT2. Qed.
Theorem type_sort_exact fe T:Q.interpret _ (typeSort T)(SourceIndex.find fe)(SourceIndex.rawTable fe)=D.typeSortPW fe T.
Proof. apply type_sort_go_exact. Qed.
Theorem head_proof_exact fe e:Q.interpret _ (headProof e)(SourceIndex.find fe)(SourceIndex.rawTable fe)=D.headProofPW fe e.
Proof.
 destruct e;cbn[headProof D.headProofPW];try reflexivity;try apply type_sort_exact.
 - cbn[Q.interpret];destruct(SourceIndex.find fe n)as[ci|];[|reflexivity].
   destruct(length l=?length(cv_lparams(toConstantVal ci)));[rewrite map_exact,type_sort_exact|];reflexivity.
 - rewrite Q.bind_interpret,I.table_exact;destruct(SourceIndex.findTable fe n)as[tbl|];[|reflexivity].
   destruct(n0<?pt_numFields tbl);[rewrite map_exact,type_sort_exact|];reflexivity.
Qed.
Theorem proof_exact fe e:Q.interpret _ (proof e)(SourceIndex.find fe)(SourceIndex.rawTable fe)=D.proofPW fe e.
Proof. induction e;cbn[proof D.proofPW];try apply head_proof_exact;assumption. Qed.
Theorem not_exact fe e:Q.interpret bool(notProof e)(SourceIndex.find fe)(SourceIndex.rawTable fe)=D.notProofFast fe e.
Proof. unfold notProof,D.notProofFast;rewrite map_exact,proof_exact;reflexivity. Qed.
Theorem is_exact fe e:Q.interpret bool(isProof e)(SourceIndex.find fe)(SourceIndex.rawTable fe)=D.isProofFast fe e.
Proof. unfold isProof,D.isProofFast;rewrite map_exact,proof_exact;reflexivity. Qed.
End SourcePromisePropRead.
Print Assumptions SourcePromisePropRead.not_exact.
Print Assumptions SourcePromisePropRead.is_exact.
