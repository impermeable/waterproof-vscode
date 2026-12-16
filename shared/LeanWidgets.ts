export type LeanWidgetData = {
  widget: { id: string; javascriptHash: string; props: unknown };
  sourcetext: string;
};

export type LeanWidgetAtPosReq = {
  position: number;
  id: string;
};

export type LeanWidgetAtPosResult = {
  jsHash: string;
  jsSource: string;
  props: unknown;
};

export type LeanWidgetAtPosResp = {
  result?: LeanWidgetAtPosResult;
  err?: string;
};

export type LeanWidgetRpcReq = {
  position: number;
  method: string;
  params: object;
  translatePosForParams?: number;
};

export type LeanWidgetRpcResp = {
  result?: unknown;
  err?: string;
};
