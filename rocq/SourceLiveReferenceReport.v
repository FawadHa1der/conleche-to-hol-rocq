(** Live.report's bounded read loop over the actual reference arrays.
    Current and start are distinct calls; no simultaneous snapshot is
    assumed. The observed current value controls whether start is read. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SourceLiveReferenceReads SourceLiveReferenceWrites SourceLiveReferenceArray SourcePoolLive.
Unset Implicit Arguments.
Module SourceLiveReferenceReport.
Module R:=SourceLiveReferenceReads.
Module W:=SourceLiveReferenceWrites.
Module L:=SourcePoolLive.
Definition withCurrent s current:=W.mkState current(W.starts s).
Definition withStart s starts:=W.mkState(W.current s)starts.
Inductive Loop who now:nat->nat->W.State->L.Summary->W.State->L.Summary->Prop:=
 |done:forall index s summary,Loop who now 0 index s summary s summary
 |quiet:forall remaining index s current summary out final,
 R.Read who index(W.current s)current(Some 0)->
 Loop who now remaining(S index)(withCurrent s current)summary out final->
 Loop who now(S remaining)index s summary out final
 |active:forall remaining index s current c starts reading summary out final,
 R.Read who index(W.current s)current(Some(S c))->
 R.Read who index(W.starts s)starts reading->
 Loop who now remaining(S index)(W.mkState current starts)
 (L.add(S c)(match reading with Some t=>t|None=>now end)summary)out final->
 Loop who now(S remaining)index s summary out final.
Definition Call who now label s out text:=exists final,
 Loop who now(length(W.current s))0 s L.empty out final /\
 text=L.render now(length(W.current s))label final.
Theorem preserved who now remaining index s summary out final:
 Loop who now remaining index s summary out final->forall values,
 W.Model values s->W.Ready who s->(exists values,W.Model values out) /\ W.Ready who out.
Proof.
 intro Actual;induction Actual as[index s summary|remaining index s current summary out final Read Rest IH|
 remaining index s current c starts reading summary out final CurrentRead StartRead Rest IH];
 intros values[CurrentModel StartModel][CurrentReady StartReady].
 - split;[exists values;split;assumption|split;assumption].
 - destruct(R.preserved who index(W.current s)current(Some 0)Read(L.current values)CurrentModel CurrentReady)
   as[[currentValues Model]Ready].
   apply(IH(L.mkLive currentValues(L.starts values)));split;assumption.
 - destruct(R.preserved who index(W.current s)current(Some(S c))CurrentRead(L.current values)CurrentModel CurrentReady)
   as[[currentValues Model]Ready].
   destruct(R.preserved who index(W.starts s)starts reading StartRead(L.starts values)StartModel StartReady)
   as[[startValues StartsModel]StartsReady].
   apply(IH(L.mkLive currentValues startValues));split;assumption.
Qed.
Theorem complete who now remaining:forall index s values summary,
 index+remaining<=length(W.current s)->W.Model values s->W.Ready who s->
 exists out final,Loop who now remaining index s summary out final /\
 (exists values,W.Model values out) /\ W.Ready who out.
Proof.
 induction remaining as[|remaining IH];intros index s values summary Bound[CurrentModel StartModel][CurrentReady StartReady].
 - exists s,summary;split;[constructor|split;[exists values;split;assumption|split;assumption]].
 - destruct(R.complete who index(L.current values)(W.current s)CurrentModel CurrentReady)
   as[current[answer[Read[Values Ready]]]];destruct Values as[currentValues Model].
   pose proof(R.size who index(W.current s)current answer Read)as Size.
   destruct answer as[c|].
   2:{ destruct(R.absent who index(W.current s)current Read)as[Missing Equal].
       apply nth_error_None in Missing;lia. }
   destruct c as[|c].
   + assert(NextBound:S index+remaining<=length(W.current(withCurrent s current)))by(cbn[withCurrent W.current];lia).
     assert(NextModel:W.Model(L.mkLive currentValues(L.starts values))(withCurrent s current))by(split;assumption).
     assert(NextReady:W.Ready who(withCurrent s current))by(split;assumption).
     destruct(IH(S index)(withCurrent s current)(L.mkLive currentValues(L.starts values))summary
      NextBound NextModel NextReady)as[out[final[Rest[FinalModel FinalReady]]]].
     exists out,final;split;[eapply quiet;[exact Read|exact Rest]|split;assumption].
   + destruct(R.complete who index(L.starts values)(W.starts s)StartModel StartReady)
     as[starts[reading[Start[StartValues StartsReady]]]];destruct StartValues as[startValues StartsModel].
     assert(NextBound:S index+remaining<=length(W.current(W.mkState current starts)))by(cbn[W.current];lia).
     assert(NextModel:W.Model(L.mkLive currentValues startValues)(W.mkState current starts))by(split;assumption).
     assert(NextReady:W.Ready who(W.mkState current starts))by(split;assumption).
     destruct(IH(S index)(W.mkState current starts)(L.mkLive currentValues startValues)
      (L.add(S c)(match reading with Some t=>t|None=>now end)summary)
      NextBound NextModel NextReady)as[out[final[Rest[FinalModel FinalReady]]]].
     exists out,final;split;[eapply active;[exact Read|exact Start|exact Rest]|split;assumption].
Qed.
Theorem callable who now label s values:W.Model values s->W.Ready who s->
 exists out text,Call who now label s out text /\ (exists values,W.Model values out) /\ W.Ready who out.
Proof.
 intros Model Ready;destruct(complete who now(length(W.current s))0 s values L.empty ltac:(lia)Model Ready)
 as[out[final[Read[FinalModel FinalReady]]]].
 exists out,(L.render now(length(W.current s))label final);split.
 - exists final;split;[exact Read|reflexivity].
 - split;assumption.
Qed.
End SourceLiveReferenceReport.
