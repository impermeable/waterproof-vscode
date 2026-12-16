import type { MessageHandlerEditor } from "@impermeable/waterproof-editor";
import { Message, MessageType, ServerStatus } from "../../shared";
import { LeanWidgetManager } from "./WidgetManager";

export function handleEditorMessage(
  editor: MessageHandlerEditor,
  msg: Message,
  leanWidgetManager: LeanWidgetManager,
): void {
  switch (msg.type) {
    case MessageType.init:
      editor.init(msg.body.value, msg.body.version);
      break;
    case MessageType.insert: {
      // Insert symbol message, retrieve the symbol from the message.
      const { symbolUnicode } = msg.body;
      if (msg.body.type === "tactics") {
        // `symbolUnicode` stores the tactic template.
        if (!symbolUnicode) {
          console.error("no template provided for snippet");
          return;
        }
        editor.handleSnippet(symbolUnicode);
      } else {
        editor.insertSymbol(symbolUnicode);
      }
      break;
    }
    case MessageType.refreshDocument:
      editor.refreshDocument(msg.body.value, msg.body.version);
      break;
    case MessageType.replaceRange: {
      const { start, end, text } = msg.body;
      editor.replaceRange(start, end, text);
      break;
    }
    case MessageType.setAutocomplete:
      // Handle autocompletion
      editor.handleCompletions(msg.body);
      break;
    case MessageType.qedStatus: {
      const statuses = msg.body; // one status for each input area, in order
      editor.setInputAreaStatus(statuses);
      break;
    }
    case MessageType.setShowLineNumbers: {
      const show = msg.body;
      editor.setShowLineNumbers(show);
      break;
    }
    case MessageType.setShowMenuItems: {
      const show = msg.body;
      editor.setShowMenuItems(show);
      break;
    }
    case MessageType.editorHistoryChange:
      editor.handleHistoryChange(msg.body);
      break;
    case MessageType.teacher:
      editor.setTeacherMode(msg.body);
      break;
    case MessageType.progress: {
      const { numberOfLines, progress } = msg.body;
      if (progress.length === 0) {
        editor.removeBusyIndicators();
        editor.reportProgress(numberOfLines, numberOfLines, "File verified");
      } else {
        const at = progress[0].range.start.line + 1;
        editor.reportProgress(
          at,
          numberOfLines,
          `Verified file up to line: ${at}`,
        );
      }
      break;
    }
    case MessageType.executionInfo: {
      const range = msg.body;
      editor.setBusyIndicator(range.from);
      break;
    }
    case MessageType.diagnostics:
      editor.setActiveDiagnostics(
        msg.body.positionedDiagnostics,
        msg.body.version,
      );
      break;
    case MessageType.serverStatus: {
      const status: ServerStatus = msg.body;
      if (status.status === "Busy") {
        editor.startSpinner();
      } else {
        editor.stopSpinner();
      }
      break;
    }
    case MessageType.themeUpdate:
      editor.updateNodeViewThemes(msg.body.theme);
      break;
    case MessageType.leanWidgetAtPosResp:
      console.log("messageType.leanWidgetAtPosResp message received");
      leanWidgetManager.resolveWidgetAtPos(msg);
      break;
    default:
      // If we reach this 'default' case, then we have encountered an unknown message type.
      console.log(`[WEBVIEW] Unrecognized message type '${msg.type}'`);
      break;
  }
}
