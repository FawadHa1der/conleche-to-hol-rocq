(** Accepted generated recursor types determine their full telescope reading.
    Scope is recovered from the actual constant check and retained closed syntax. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics SpineModel BlockInstall BlockPositivity BlockRecursor
  OpenSyntaxFacts OpenTyping FlatPosMono FlatTeleAcc HoleMono HoleFrame U4Slots FieldInvariants CtorReturn DeclaredCrestReading
  FlatFieldTelescope RecursiveHypothesis RecursiveSlotModel GeneratedMotiveReading GeneratedPrefixReading GeneratedIHReading TelescopeFunctionReading RecordedFieldReading BlockRecCheck BlockRecursorFacts GeneratedPrefixClosed FlatConstructorInstall MotiveSlotFacts GeneratedRecursorTypeReading.
Import ListNotations.
Unset Implicit Arguments.
Module GeneratedCheckedSignature.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck OpenSyntaxFacts OpenTyping FlatPositivityMono.
Section Reading.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Theorem checked:forall ops g k rc incoming c cv s,
  classRecTyOk ops env g k rc incoming c=ret cv->
  prefixBinders g=Some(genPrefix g)->length(genParams g)=genNumParams g->
  GeneratedPrefixClosed.SourceClosed g->GeneratedPrefixClosed.Closed(nth c(genFormerTys g)defaultExpr)->
  motiveSlot(mkClassRead(genSlots g)[])c=Some s->
  exists ifs major,genMajor g c(length(genPrefix g))=Some(ifs,major) /\ forall rho,
  interp cval env phi rho(cv_type cv)=
  RecursiveHypothesis.piArgs C M H cval env phi rho(FlatTelescopeAccessibility.readFields 0(genPrefix g))
    (fun values=>RecursiveHypothesis.piArgs C M H cval env phi(HoleMonotonicity.consList values rho)
      (FlatTelescopeAccessibility.readFields(length(genPrefix g))(map fvarTypeD ifs))
      (fun ys=>piV(interp cval env phi(HoleMonotonicity.consList ys(HoleMonotonicity.consList values rho))
        (readAt(length(genPrefix g)+length ifs)major))
        (fun v=>SpineModel.apps(nth(genNumParams g+s)values(P.pt C M))(ys++[v])))).
Proof.
  intros ops g k rc incoming c cv s checked prefix count closed former hs.
  destruct(BlockRecursorFacts.classRecTyOk_generated _ _ _ _ _ _ _ _ checked)
    as[target[width[majorIndex[named[levels[generated[validated same]]]]]]].
  destruct(GeneratedRecursorTypeReading.generated_parts g c(cv_type cv)generated)as[ifs[major[hg rebuilt]]].
  destruct(GeneratedMotiveReading.genMajor_parts _ _ _ _ _ hg)as[tail[leaf[hinst[ho hmaj]]]].
  pose proof(proj1(openPisAtFvars_vars _ _ _ _ _ ho))as hlen;rewrite <-hlen in ho.
  destruct(MotiveSlotFacts.prefix_motive g(genPrefix g)c s prefix count hs)as[motiveTy[slot motive]].
  assert(hpos:genNumParams g+s<length(genPrefix g))by(apply nth_error_Some;rewrite slot;discriminate).
  destruct(GeneratedPrefixClosed.genMajor_closed _ _ _ _ _ hg former(proj1(proj2(proj2 closed))c))
    as[indexClosed majorClosed].
  assert(hfields:ConstructorU4Slots.FieldsScoped 0(genPrefix g++map fvarTypeD ifs++[major])).
  { apply GeneratedPrefixClosed.telescope_scope with
      (body:=mkAppN(motVar g c)(ifs++[EFVar(length(genPrefix g)+length ifs)major])).
    - apply Forall_app;split;[exact(GeneratedPrefixClosed.prefix_closed g _ prefix closed)|].
      apply Forall_app;split;[exact indexClosed|constructor;[exact majorClosed|constructor]].
    - rewrite <-rebuilt.
      pose proof(FlatConstructorInstallation.hasFvar_range _
        (proj1(proj2(proj2(proj2(proj2 validated))))))as nofree;lia. }
  rewrite rebuilt.
  assert(hbody:Scoped(length(genPrefix g)+length ifs+1)
    (mkAppN(motVar g c)(ifs++[EFVar(length(genPrefix g)+length ifs)major]))).
  { apply RecordedFieldReading.apps_scope.
    - unfold motVar,slotVar;rewrite hs;split;cbn[fvarRange bvarBound];lia.
    - apply Forall_forall;intros e he;apply in_app_iff in he as[he|he].
      + pose proof(GeneratedRecursorTypeReading.openers_scope _ _ _ _ _ ho)as hh;apply Forall_forall with(x:=e)in hh;[destruct hh;split;lia|exact he].
      + destruct he as[<-|[]];split;cbn[fvarRange bvarBound];lia. }
  exists ifs,major;split;[exact hg|intro rho].
  pose proof(TelescopeFunctionReading.closePi_read C M H cval env phi _ 0
    (mkAppN(motVar g c)(ifs++[EFVar(length(genPrefix g)+length ifs)major]))hfields
    ltac:(rewrite !length_app,length_map;cbn[length];destruct hbody;lia)rho)as he.
  unfold readAt in he at 1;rewrite DeclaredConstructorReading.closeN_no_free in he.
  2:{ pose proof(ConstructorU4Slots.closeTelescope_fvarRange _ 0
      (mkAppN(motVar g c)(ifs++[EFVar(length(genPrefix g)+length ifs)major]))hfields
      ltac:(rewrite !length_app,length_map;cbn[length];destruct hbody;lia));lia. }
  unfold ST in he;unfold ST;rewrite he;rewrite !GeneratedRecursorTypeReading.fields_append,!GeneratedRecursorTypeReading.piArgs_append;cbn[Nat.add].
  apply(RecursiveSlotModel.types_congr C M H cval env phi);intros values hv.
  pose proof(ConstructorReturnReading.spineFit_length V ST cval env phi _ _ _ hv)as hvlen;
    rewrite ConstructorFieldInvariants.readFields_length in hvlen.
  rewrite GeneratedRecursorTypeReading.piArgs_append.
  apply(RecursiveSlotModel.types_congr C M H cval env phi);intros ys hy.
  pose proof(ConstructorReturnReading.spineFit_length V ST cval env phi _ _ _ hy)as hylen;
    rewrite ConstructorFieldInvariants.readFields_length,length_map in hylen.
  rewrite length_map;cbn[FlatTelescopeAccessibility.readFields RecursiveHypothesis.piArgs];apply piV_congr;intros v hvm.
  rewrite !length_app,length_map;cbn[length];
    rewrite <-(FlatFieldTelescope.consList_append V values(ys++[v])rho),<-(FlatFieldTelescope.consList_append V ys[v](HoleMonotonicity.consList values rho));
    cbn[HoleMonotonicity.consList].
  replace(length(genPrefix g)+(length ifs+1))with(length(genPrefix g)+length ifs+1)by lia.
  exact(GeneratedRecursorTypeReading.body_read C M H cval env phi g c s(length(genPrefix g))(length ifs)tail ifs leaf major hs hpos ho values ys rho v hvlen hylen).
Qed.
End Reading.
End GeneratedCheckedSignature.
Print Assumptions GeneratedCheckedSignature.checked.
