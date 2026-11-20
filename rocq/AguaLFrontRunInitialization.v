(** Successful actual front_run exposes its real initialization call and
    continuation, rather than a supplied initialization-stage observation. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLFrontRunCode.
Import ListNotations X64Words AguaL AguaLStage AguaLFrontRunCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontRunInitialization.
Local Opaque invoke exec.
Theorem front_run_initialization p fuel name initName lineName s values final:
 lookup p name=Some(exactFrontRun initName lineName)->
 invoke p(exec p fuel)name[]s=Ok(values,final)->
 exists k initValues ready signal last,
 fuel=Datatypes.S k/\invoke p(exec p k)initName[](State(heap s)(localsInit[]))=Ok(initValues,ready)/\
 step p(exec p k)(frontRunTail lineName)(setLocs ready[1%nat]initValues)=Ok(signal,last)/\
 values=retVal signal/\final=State(heap last)(locals s).
Proof.
 intros Lookup Run;apply invoke_body with(fd:=exactFrontRun initName lineName)in Run;[|exact Lookup].
 destruct Run as[signal[last[Body[Values Final]]]];destruct fuel as[|fuel];[discriminate|].
 change(step p(exec p fuel)(frontRunBody initName lineName)(State(heap s)(localsInit[]))=Ok(signal,last))in Body.
 unfold frontRunBody in Body;cbn[step evalArgs bind]in Body.
 destruct(invoke p(exec p fuel)initName[](State(heap s)(localsInit[])))as[[initValues ready]|error]eqn:Init;cbn[bind]in Body;[|discriminate].
 exists fuel,initValues,ready,signal,last;repeat split;assumption||reflexivity.
Qed.
Theorem front_run_memory_initialization p fuel name initName lineName m saved values final:
 lookup p name=Some(exactFrontRun initName lineName)->
 invoke p(exec p fuel)name[](State m saved)=Ok(values,final)->
 exists k initValues ready signal last,
 fuel=Datatypes.S k/\invoke p(exec p k)initName[](State m(localsInit[]))=Ok(initValues,ready)/\
 step p(exec p k)(frontRunTail lineName)(setLocs ready[1%nat]initValues)=Ok(signal,last)/\
 values=retVal signal/\final=State(heap last)saved.
Proof. intros Lookup Run;exact(front_run_initialization p fuel name initName lineName(State m saved)values final Lookup Run). Qed.
End AguaLFrontRunInitialization.
Print Assumptions AguaLFrontRunInitialization.front_run_initialization.
