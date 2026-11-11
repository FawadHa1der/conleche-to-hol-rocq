(** GenRecAssembly.genIhdAV/genCallT: the actual generated recursor call
    graph. Callees are recursor positions (not positivity-node positions);
    domains, indices and applied fields are read from each actual ihParts.
    Upstream's fallback values are retained and successful-run facts are
    proved separately, rather than hidden in this definition. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics UnionRec
  BlockParts BlockInstall BlockPositivity BlockRecursor OpenTyping HoleMono FlatTeleAcc GeneratedSlotList.
Import ListNotations.
Unset Implicit Arguments.
Module GeneratedCallData.
Import BlockInstallation BlockPositivity BlockRecursors OpenTyping.
Definition defaultCtor:=mkClassCtor InductiveBlocks.defaultCV 0 [] defaultExpr defaultExpr.
Definition classOf rd c:=nth c(readClasses rd)0.
Definition constructor g rd c j:=nth j(nth(classOf rd c)(genCtors g)[])defaultCtor.
Definition recursor rd t:=match findNatIdx(readClasses rd)t with Some r=>r|None=>0 end.
Record Data:=mkData{callee:nat;domains:list Expr;indices:list Expr;applied:Expr}.
Definition row g rd x fvs ws(q:nat*(nat*nat)):=
  let depth:=length(genPrefix g)+ctorNumFields x in
  let parts:=match ihParts g(fst(snd q))(snd(snd q))(nth(fst q)ws defaultExpr)depth with
    |Some parts=>parts|None=>([],[])end in
  mkData(recursor rd(fst(snd q)))
    (FlatTelescopeAccessibility.readFields depth(map fvarTypeD(fst parts)))
    (map(readAt(depth+length(fst parts)))(snd parts))
    (readAt(depth+length(fst parts))(mkAppN(nth(fst q)fvs defaultExpr)(fst parts))).
Definition data g rd c j:=let x:=constructor g rd c j in
  let fvs:=match openPisAtFvars(ctorNumFields x)(ctorDeclared x)(length(genPrefix g))with
    |Some(fvs,_)=>fvs|None=>[]end in
  let ws:=match targetPiDomsWith fvs(ctorWalked x)with Some ws=>ws|None=>[]end in
  map(row g rd x fvs ws)(GeneratedSlotList.rows x).
Section Calls.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat)(tup:nat->list V->V)(base:nat->V).
Definition valuation(prefix fields args:list V):=HoleMonotonicity.consList args(HoleMonotonicity.consList(prefix++fields)base).
Definition targetValue q prefix fields args:=UnionRecursion.tagged C M(callee q)
  (tup(callee q)(map(interp cval env phi(valuation prefix fields args))(indices q)))
  (interp cval env phi(valuation prefix fields args)(applied q)).
Definition Calls(ihd:nat->nat->list Data)(prefix:list V)c j fields target:Prop:=
  exists q,In q(ihd c j) /\exists args,
    HoleMonotonicity.SpineFit cval env phi(HoleMonotonicity.consList(prefix++fields)base)(domains q)args /\
    target=targetValue q prefix fields args.
Theorem row_call:forall g rd c j x fvs ws prefix fields target,
  constructor g rd c j=x->
  (exists rest,openPisAtFvars(ctorNumFields x)(ctorDeclared x)(length(genPrefix g))=Some(fvs,rest))->
  targetPiDomsWith fvs(ctorWalked x)=Some ws->
  Calls(data g rd)prefix c j fields target<->exists q,In q(GeneratedSlotList.rows x) /\exists args,
    HoleMonotonicity.SpineFit cval env phi(HoleMonotonicity.consList(prefix++fields)base)(domains(row g rd x fvs ws q))args /\
    target=targetValue(row g rd x fvs ws q)prefix fields args.
Proof.
  intros g rd c j x fvs ws prefix fields target selected[rest opened]restored.
  unfold Calls,data;rewrite selected,opened,restored;split.
  - intros[q[member rest']];apply in_map_iff in member as[r[<- member]];exists r;auto.
  - intros[q[member rest']];exists(row g rd x fvs ws q);split;[apply in_map;exact member|exact rest'].
Qed.
End Calls.
End GeneratedCallData.
Print Assumptions GeneratedCallData.row_call.
