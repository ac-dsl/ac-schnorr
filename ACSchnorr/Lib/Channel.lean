/-
# Wires and channels

An insecure wire (`WIRE`): Eve reads everything on it and decides what reaches Bob. An authenticated
channel (`CHANNEL`): Eve sees every message and decides what Bob receives, and when, but Bob
receives a message only if Alice sent it. Their blocking converters say what nobody attacking
means: everything goes through, in order. Ported from AC_DSL's library. (Parameters are named
apart from the signature scheme's types, `T` and `Msg`: a reference elaborated where a scheme is in
use supplies a parameter named like one of its types twice.)
-/
import ACLang
import ACClassical.KlPMF

open AcSpec

noncomputable section

namespace ACSchnorr

model ACClassical.KlPMF

resource WIRE (T : Type) where
  -- An insecure wire: Alice puts items on it; Eve reads everything on it and decides what reaches
  -- Bob's inbox, including items Alice never put there.
  interface A : Put T => Done
  interface B : Take => Got (Option T)
  interface E
    Read     => Wire (List T)
    Inject T => Done
  state wire  : List T := []      -- what Alice put on the wire
  state inbox : List T := []      -- what Eve handed Bob, not yet taken
  rule put:    on A.Put x do wire := wire push x
                             reply A.Done
  rule read:   on E.Read do reply E.Wire wire
  rule inject: on E.Inject x do inbox := inbox push x
                                reply E.Done
  rule take:
    on B.Take
    do when inbox is empty: reply B.Got none
       let x := inbox head
       inbox := inbox tail
       reply B.Got (some x)

-- Nobody attacking: each `Flush` carries the next item on the wire to Bob.
blocking relay (T : Type) for E of WIRE T :=
  interface out : Flush => Done
  state n : Nat := 0
  on out.Flush =>
    w <- E.Read
    let p := w at n
    when p is none: reply out.Done
    E.Inject (p value)
    n := n + 1
    reply out.Done

resource CHANNEL (Msg : Type) where
  -- An authenticated channel, for any number of messages. Eve sees every message Alice sends and
  -- decides what Bob receives, and when: any message, any number of times, in any order, or a
  -- dud. Bob receives a message only if Alice has sent it by the time he receives it.
  interface A : Send Msg => Sent
  interface B : Receive => Got (Option Msg)
  interface E
    Read        => Messages (List Msg)  -- everything Alice has sent, in order
    Deliver Msg => Done                 -- hand Bob this message
    Dud         => Done                 -- hand Bob nothing
  state sent  : List Msg          := []
  state inbox : List (Option Msg) := []
  rule send:    on A.Send m do sent := sent push m
                               reply A.Sent
  rule read:    on E.Read do reply E.Messages sent
  rule deliver: on E.Deliver m do inbox := inbox push (some m)
                                  reply E.Done
  rule dud:     on E.Dud do inbox := inbox push none
                            reply E.Done
  rule receive:
    on B.Receive
    do when inbox is empty: reply B.Got none
       let x := inbox head
       inbox := inbox tail
       when x is none: reply B.Got none
       let m := x value
       when m not in sent: reply B.Got none   -- Alice has not sent it: nothing
       reply B.Got (some m)

-- Nobody attacking: each `Flush` hands Bob the next message Alice sent.
blocking quiet (Msg : Type) for E of CHANNEL Msg :=
  interface out : Flush => Done
  state n : Nat := 0
  on out.Flush =>
    ms <- E.Read
    let next := ms at n
    when next is none: reply out.Done
    E.Deliver (next value)
    n := n + 1
    reply out.Done

end ACSchnorr
