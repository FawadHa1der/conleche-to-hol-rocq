(** The actual restored IH indices read as the surviving source leaf
    arguments. Member and ancestor heads read at the admitted hole;
    container parameters read below the constructor/call extension. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics SpineModel
  BlockInstall BlockRecursor BlockPositivity OpenTyping FlatPosMono HoleMono FlatTeleAcc CtorReturn FlatFieldTelescope SourceFieldCallCore
  RestoredTelescopeSyntax RestoredRecursivePath CallSubstitutionSyntax CallOpenedTelescope
  CallIndexSplit CallArgumentReadings CallSubstitutionReading.
Import ListNotations.
Unset Implicit Arguments.
Module SourceCallLeafReading.
Import BlockInstallation BlockRecursors BlockPositivity OpenTyping FlatPositivityMono RestoredTelescopeSyntax CallSubstitutionSyntax.
Section Reading.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(ctx:NestCtx)(phi:Name->nat)(base:nat->V)(xs:list V).
Local Abbreviation cv:=(em_cval model).
Definition ruleValues rp(fvs:list Expr)fs ys indices:=map(fun w=>interp cv env phi
  (HoleMonotonicity.consList ys(HoleMonotonicity.consList(xs++fs)base))
  (readAt(rp+length fvs+length ys)w))indices.
Definition walkValues(prog:list NestHole)i fs sigma ys args:=map(fun a=>interp cv env phi
  (HoleMonotonicity.consList ys(HoleMonotonicity.consList(firstn i fs)sigma))
  (readAt(hiAt ctx(length prog)+i+length ys)a))args.
Theorem indices:forall prog i rp fvs fs sigma leaf ds,
  i<=length fvs->fvarRange leaf<=hiAt ctx(length prog)+i+length ds->
  let f:=imagesAfter(nestHoleImg ctx prog)(hiAt ctx(length prog))(firstn i fvs)in
  let vs:=RestoredRecursivePath.restoredVars f(hiAt ctx(length prog)+i)(rp+length fvs)ds in
  let image:=imagesAfter f(hiAt ctx(length prog)+i)vs in
  SourceFieldCallCore.Result C M H env model ctx phi base xs prog i rp fvs fs sigma leaf(map fvarTypeD vs)->
  forall ys,HoleMonotonicity.SpineFit cv env phi(HoleMonotonicity.consList(xs++fs)base)
    (FlatTelescopeAccessibility.readFields(rp+length fvs)(map fvarTypeD vs))ys->
  forall pre np,length pre<=np->
  (forall a,In a(skipn(np-length pre)(getAppArgs leaf))->nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))a=false)->
  ruleValues rp fvs fs ys(skipn np(pre++map(replaceFVars image)(getAppArgs leaf)))=
    walkValues prog i fs sigma ys(skipn(np-length pre)(getAppArgs leaf)).
Proof.
  intros prog i rp fvs fs sigma leaf ds before scope f vs image result ys fit pre np prefix free.
  destruct(result ys fit)as[count[typed[element readings]]].
  unfold ruleValues,walkValues;rewrite CallIndexSplit.skip_prefix by exact prefix.
  rewrite skipn_map,map_map;apply map_ext_in;intros a inside.
  apply In_nth_error in inside as[j selected].
  assert(found:nth_error(getAppArgs leaf)(np-length pre+j)=Some a)by(rewrite nth_error_skipn in selected;exact selected).
  apply(readings _ _ _ found).
  - apply free;apply(nth_error_In _ _ selected).
  - apply(CallOpenedTelescope.leaf ctx prog fvs i(rp+length fvs)ds a before).
    apply(CallIndexSplit.args_range leaf _ scope a);apply(nth_error_In _ _ found).
Qed.
Theorem hole:forall prog i rp fvs fs sigma leaf ws ys v ty,
  i<=length fs->v<hiAt ctx(length prog)->getAppFn leaf=EFVar v ty->
  SourceFieldCallCore.Result C M H env model ctx phi base xs prog i rp fvs fs sigma leaf ws->
  HoleMonotonicity.SpineFit cv env phi(HoleMonotonicity.consList(xs++fs)base)
    (FlatTelescopeAccessibility.readFields(rp+length fvs)ws)ys->
  P.mem C(SpineModel.apps(nth i fs(P.pt C M))ys)
    (SpineModel.apps(sigma(hiAt ctx(length prog)-1-v))(walkValues prog i fs sigma ys(getAppArgs leaf))).
Proof.
  intros prog i rp fvs fs sigma leaf ws ys v ty before bound head result fit.
  destruct(result ys fit)as[count[typed[element readings]]].
  unfold walkValues;rewrite head in element.
  assert(hread:interp cv env phi(HoleMonotonicity.consList ys(HoleMonotonicity.consList(firstn i fs)sigma))
    (readAt(hiAt ctx(length prog)+i+length ys)(EFVar v ty))=sigma(hiAt ctx(length prog)-1-v)).
  { rewrite FlatFieldTelescope.consList_append.
    replace(hiAt ctx(length prog)+i+length ys)with(hiAt ctx(length prog)+length(firstn i fs++ys))
      by(rewrite length_app,length_firstn,Nat.min_l by exact before;lia).
    exact(CallArgumentReadings.head_fvar C M H cv env phi _ _ _ _ _ bound). }
  unfold ST in *;rewrite hread in element;exact element.
Qed.
Theorem container_arguments:forall prog i fs sigma ys leaf np indexValues,
  i<=length fs->np<=length(getAppArgs leaf)->Forall(Scoped(hiAt ctx(length prog)))(firstn np(getAppArgs leaf))->
  indexValues=walkValues prog i fs sigma ys(skipn np(getAppArgs leaf))->
  walkValues prog i fs sigma ys(getAppArgs leaf)=
    map(fun a=>interp cv env phi sigma(readAt(hiAt ctx(length prog))a))(firstn np(getAppArgs leaf))++indexValues.
Proof.
  intros prog i fs sigma ys leaf np indexValues before bound scoped ->.
  unfold walkValues;rewrite FlatFieldTelescope.consList_append.
  replace(hiAt ctx(length prog)+i+length ys)with(hiAt ctx(length prog)+length(firstn i fs++ys))
    by(rewrite length_app,length_firstn,Nat.min_l by exact before;lia).
  rewrite <-(firstn_skipn np(getAppArgs leaf))at 1;rewrite map_app;f_equal.
  apply map_ext_in;intros a inside;apply CallSubstitutionReading.old_read.
  exact(proj1(Forall_forall _ _)scoped a inside).
Qed.
Theorem generated_hole:forall prog i rp fvs fs sigma leaf ds v ty,
  i<=length fvs->i<=length fs->fvarRange leaf<=hiAt ctx(length prog)+i+length ds->
  v<hiAt ctx(length prog)->getAppFn leaf=EFVar v ty->
  (forall a,In a(getAppArgs leaf)->nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))a=false)->
  let f:=imagesAfter(nestHoleImg ctx prog)(hiAt ctx(length prog))(firstn i fvs)in
  let vs:=RestoredRecursivePath.restoredVars f(hiAt ctx(length prog)+i)(rp+length fvs)ds in
  let image:=imagesAfter f(hiAt ctx(length prog)+i)vs in
  SourceFieldCallCore.Result C M H env model ctx phi base xs prog i rp fvs fs sigma leaf(map fvarTypeD vs)->
  forall ys,HoleMonotonicity.SpineFit cv env phi(HoleMonotonicity.consList(xs++fs)base)
    (FlatTelescopeAccessibility.readFields(rp+length fvs)(map fvarTypeD vs))ys->forall pre,
  let is:=ruleValues rp fvs fs ys(skipn(length pre)(pre++map(replaceFVars image)(getAppArgs leaf)))in
  length is=length(getAppArgs leaf) /\
  P.mem C(SpineModel.apps(nth i fs(P.pt C M))ys)(SpineModel.apps(sigma(hiAt ctx(length prog)-1-v))is).
Proof.
  intros prog i rp fvs fs sigma leaf ds v ty before fieldBefore scope bound head free f vs image result ys fit pre is.
  pose proof(indices prog i rp fvs fs sigma leaf ds before scope result ys fit pre(length pre)ltac:(lia))as equal.
  rewrite Nat.sub_diag in equal;cbn[skipn]in equal;specialize(equal free).
  change(is=walkValues prog i fs sigma ys(getAppArgs leaf))in equal;rewrite equal;split.
  - unfold walkValues;apply length_map.
  - exact(hole prog i rp fvs fs sigma leaf(map fvarTypeD vs)ys v ty fieldBefore bound head result fit).
Qed.
End Reading.
End SourceCallLeafReading.
Print Assumptions SourceCallLeafReading.indices.
Print Assumptions SourceCallLeafReading.hole.
Print Assumptions SourceCallLeafReading.generated_hole.
