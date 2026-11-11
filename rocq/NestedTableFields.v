(** Full table scope is propagated through the actual field and
    constructor loops. Recursive walks return framed normal forms and
    preserve the table; each new record is proved scoped before append. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity FlatPosMono SourceFrame SourceFramedReading
  ParameterContextBridge NestedPosDeriv NestedConstructorDerivation SourceCallImages NestedRecordScopes.
Import ListNotations.
Unset Implicit Arguments.
Module NestedTableFields.
Import BlockInstallation BlockPositivity FlatPositivityMono NestedPositivity.
Definition StateScoped ctx st:=Forall(fun entry=>Scoped(ctxNumParams ctx)(nfType entry))(stateCtorNfs st).
Definition WalkScoped ctx(rec:Walk):Prop:=forall prog dep kb e st kind nf out,
  rec prog dep kb e st=ret(kind,(nf,out))->SourceFrame.Frame dep e->
  SourceCallImages.Progressive ctx prog->StateScoped ctx st->SourceFrame.Frame dep nf /\StateScoped ctx out.
Theorem fields:forall ctx rec,WalkScoped ctx rec->forall n prog base j cur st kinds nds res out,
  nestFields rec prog base n j cur st=ret(kinds,(nds,(res,out)))->SourceFrame.Frame(base+j)cur->
  SourceCallImages.Progressive ctx prog->StateScoped ctx st->
  SourceFrame.Frame(base+j)(closeTelescope nds(base+j)res) /\StateScoped ctx out.
Proof.
  intros ctx rec callback n;induction n;intros prog base j cur st kinds nds res out run framed progressive table.
  - cbn[nestFields]in run;inversion run;subst;exact(conj framed table).
  - destruct cur;try discriminate;cbn[nestFields]in run.
    apply bind_ok in run as[[kind[nd mid]][head run]];
      apply bind_ok in run as[[tailKinds[tailFields[leaf last]]][tail run]];inversion run;subst kinds nds res out.
    destruct(ParameterContextBridge.frame_pi_parts _ _ _ framed)as[domain[scope[bound leaves]]].
    destruct(callback prog(base+j)0 cur1 st kind nd mid head domain progressive table)as[normalFrame middle].
    assert(opened:SourceFrame.Frame(base+S j)(instantiate1 cur2(EFVar(base+j)cur1)0)).
    { replace(base+S j)with(S(base+j))by lia;apply SourceFrame.frame_open;assumption. }
    destruct(IHn prog base(S j)_ mid tailKinds tailFields leaf last tail opened progressive middle)as[body final].
    split;[cbn[closeTelescope];apply SourceFrame.frame_inferred_pi;[exact normalFrame|replace(S(base+j))with(base+S j)by lia;exact body]|exact final].
Qed.
Theorem constructors:forall ctx ops env rec,
  (forall crest,WalkScoped ctx(rec crest))->Forall(Scoped(ctxNumParams ctx))(ctxParams ctx)->
  forall cs prog hi us ds names holes st normals out,
  nestCtors ctx ops env rec prog hi us ds names holes cs st=ret(normals,out)->
  hi=hiAt ctx(length prog)->SourceCallImages.Progressive ctx prog->
  NestedConstructorDerivation.CrestFrames hi us ds names holes cs->StateScoped ctx st->StateScoped ctx out.
Proof.
  intros ctx ops env rec callbacks parameters cs;induction cs as[|[cv nf]cs IH];intros prog hi us ds names holes st normals out run depth progressive crests table.
  - cbn[nestCtors]in run;inversion run;subst;exact table.
  - cbn[nestCtors]in run;apply bind_ok in run as[[][distinct run]];
      apply bind_ok in run as[crest[crestRun run]];apply unwrap_ok in crestRun;
      apply bind_ok in run as[ty[inferred run]];apply bind_ok in run as[sv[sorted run]];
      apply bind_ok in run as[[ks[nds[cur mid]]][walk run]];
      apply bind_ok in run as[[][unused run]];apply bind_ok in run as[[][returned run]];
      apply bind_ok in run as[[rest final][tail run]];inversion run;subst normals out.
    pose proof(crests cv nf(or_introl eq_refl)crest crestRun)as framed.
    destruct(fields ctx(rec crest)(callbacks crest)nf prog hi 0 crest st ks nds cur mid walk
      ltac:(rewrite Nat.add_0_r;exact framed)progressive table)as[output middle].
    rewrite Nat.add_0_r in output.
    eapply IH;[exact tail|exact depth|exact progressive| |].
    + intros c n inside e accepted;exact(crests c n(or_intror inside)e accepted).
    + unfold StateScoped;cbn[stateCtorNfs];apply Forall_app;split;[exact middle|constructor;[|constructor]].
      unfold nestCtorNf;cbn[nfType];apply NestedRecordScopes.restored;[exact parameters|exact progressive|rewrite <-depth;exact(SourceFramedReading.scope _ _ output)].
Qed.
End NestedTableFields.
Print Assumptions NestedTableFields.constructors.
