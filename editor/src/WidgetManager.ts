import {
  LeanWidgetAtPosResult,
  LeanWidgetRpcResp,
  Message,
  MessageType,
} from "../../shared";

export class LeanWidgetManager {
  private pendingRpcCalls = new Map<
    number,
    { resolve: (value: unknown) => void; reject: (reason: Error) => void }
  >();

  private pendingWidgetRequests = new Map<
    number,
    {
      resolve: (value: LeanWidgetAtPosResult) => void;
      reject: (reason: Error) => void;
    }
  >();

  private nextReqId = 0;

  constructor(private readonly sendMessage: (msg: Message) => void) {}

  public async requestWidgetAt(textPos: number, id: string) {
    const requestId = this.nextReqId++;
    return new Promise<LeanWidgetAtPosResult>((resolve, reject) => {
      this.pendingWidgetRequests.set(requestId, {
        resolve,
        reject,
      });
      console.log("Requesting widget source at", textPos);
      this.sendMessage({
        type: MessageType.leanWidgetAtPosReq,
        body: { id, position: textPos },
        requestId,
      });
    });
  }

  public async rpcReq<T>(
    position: number,
    method: string,
    params: object,
    translatePosForParams?: number,
  ): Promise<T> {
    const reqId = this.nextReqId++;
    return new Promise<T>((resolve, reject) => {
      this.pendingRpcCalls.set(reqId, {
        resolve: (val) => resolve(val as T),
        reject,
      });
      console.log("RpcCall! ", method, position, params);
      this.sendRpcMessageWrapper(
        reqId,
        method,
        position,
        params,
        translatePosForParams,
      );
    });
  }

  public resolveRpcResp(
    msg: Extract<Message, { type: MessageType.leanWidgetRpcResp }>,
  ): void {
    const reqId = msg.requestId;
    if (reqId === undefined) return;

    const pending = this.pendingRpcCalls.get(reqId);
    if (!pending) return;

    this.pendingRpcCalls.delete(reqId);

    const resp: LeanWidgetRpcResp = msg.body;
    if (resp.err !== undefined) {
      pending.reject(new Error(resp.err));
    } else {
      pending.resolve(resp.result);
    }
  }

  public resolveWidgetAtPos(
    msg: Extract<Message, { type: MessageType.leanWidgetAtPosResp }>,
  ): void {
    console.log("blub", msg);
    const reqId = msg.requestId;
    if (reqId === undefined) return;

    const pending = this.pendingWidgetRequests.get(reqId);
    if (!pending) return;

    this.pendingWidgetRequests.delete(reqId);

    const resp = msg.body;
    if (resp.err !== undefined) {
      console.log("rejected due to error");
      pending.reject(new Error(resp.err));
    } else {
      if (resp.result === undefined) {
        console.log("rejected due to no result");
        pending.reject(new Error("No result attached"));
      } else {
        pending.resolve(resp.result);
      }
    }
  }

  private sendRpcMessageWrapper(
    requestId: number,
    method: string,
    position: number,
    params: object,
    translatePosForParams?: number,
  ) {
    this.sendMessage({
      type: MessageType.leanWidgetRpcReq,
      requestId,
      body: { method, position, params, translatePosForParams },
    });
  }
}
